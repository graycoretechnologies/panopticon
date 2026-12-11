package com.graycore.panopticon;
import com.destroystokyo.paper.event.player.PlayerElytraBoostEvent;
import com.destroystokyo.paper.event.player.PlayerPickupExperienceEvent;
import com.destroystokyo.paper.event.player.PlayerSetSpawnEvent;
import com.destroystokyo.paper.event.server.AsyncTabCompleteEvent;
import com.destroystokyo.paper.profile.PlayerProfile;
import com.google.gson.Gson;
import com.google.gson.GsonBuilder;
import com.google.gson.JsonArray;
import com.google.gson.JsonObject;
import com.google.gson.JsonParser;
import io.papermc.paper.event.player.AsyncChatEvent;
import io.papermc.paper.event.player.PlayerPurchaseEvent;
import io.papermc.paper.event.player.PlayerTradeEvent;
import net.kyori.adventure.text.Component;
import net.kyori.adventure.text.format.TextColor;
import net.kyori.adventure.text.serializer.plain.PlainTextComponentSerializer;
import org.bukkit.*;
import org.bukkit.ban.ProfileBanList;
import org.bukkit.block.Block;
import org.bukkit.block.Container;
import org.bukkit.block.DoubleChest;
import org.bukkit.command.*;
import org.bukkit.enchantments.Enchantment;
import org.bukkit.entity.EntityType;
import org.bukkit.entity.HumanEntity;
import org.bukkit.entity.Item;
import org.bukkit.entity.Player;
import org.bukkit.event.*;
import org.bukkit.event.block.*;
import org.bukkit.event.enchantment.EnchantItemEvent;
import org.bukkit.event.entity.*;
import org.bukkit.event.hanging.HangingBreakByEntityEvent;
import org.bukkit.event.hanging.HangingPlaceEvent;
import org.bukkit.event.inventory.*;
import org.bukkit.event.player.*;
import org.bukkit.event.server.RemoteServerCommandEvent;
import org.bukkit.event.server.ServerCommandEvent;
import org.bukkit.event.vehicle.VehicleEnterEvent;
import org.bukkit.event.vehicle.VehicleExitEvent;
import org.bukkit.event.vehicle.VehicleMoveEvent;
import org.bukkit.event.world.LootGenerateEvent;
import org.bukkit.inventory.*;
import org.bukkit.inventory.meta.BlockStateMeta;
import org.bukkit.inventory.meta.Damageable;
import org.bukkit.inventory.meta.ItemMeta;
import org.bukkit.plugin.java.JavaPlugin;
import org.bukkit.potion.PotionEffect;
import org.bukkit.util.Vector;
import java.io.*;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.security.MessageDigest;
import java.time.Duration;
import java.time.Instant;
import java.time.ZoneOffset;
import java.time.format.DateTimeFormatter;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.locks.ReentrantLock;
import java.util.stream.Collectors;
public final class Panopticon extends JavaPlugin implements Listener {
    private static final String VERSION = "4.6.4";
    private static final String VENDOR = "GrayCore Technology";
    private static final int MAX_BUFFER_CHARS = 65_536;
    private static final Gson GSON = new GsonBuilder().setPrettyPrinting().disableHtmlEscaping().create();
    private static final DateTimeFormatter TS = DateTimeFormatter.ofPattern("yyyy-MM-dd HH:mm:ss.SSS").withZone(ZoneOffset.UTC);
    private final Map<UUID, SessionRecord> sessions = new ConcurrentHashMap<>();
    private final Map<UUID, LiveState> live = new ConcurrentHashMap<>();
    private final Map<UUID, Map<Material, Integer>> prevCounts = new ConcurrentHashMap<>();
    private final Map<String, ContainerInfo> containers = new ConcurrentHashMap<>();
    private final Map<String, Set<UUID>> ipIndex = new ConcurrentHashMap<>();
    private final Map<UUID, Heat> heat = new ConcurrentHashMap<>();
    private final Map<UUID, Detect> detect = new ConcurrentHashMap<>();
    private final Set<UUID> watched = ConcurrentHashMap.newKeySet();
    private final Deque<LedgerEntry> ledger = new ArrayDeque<>();
    private final ReentrantLock ledgerLock = new ReentrantLock();
    private final Deque<ScanJob> scans = new ArrayDeque<>();
    private final ReentrantLock scanLock = new ReentrantLock();
    private final Map<Material, Double> values = new EnumMap<>(Material.class);
    private final Set<Material> currency = EnumSet.noneOf(Material.class);
    private final Map<UUID, Map<Material, Integer>> holdings = new ConcurrentHashMap<>();
    private final Map<UUID, Map<Material, Integer>> winIn = new ConcurrentHashMap<>();
    private final Map<UUID, Map<Material, Integer>> winOut = new ConcurrentHashMap<>();
    private final Map<String, Stash> stashes = new ConcurrentHashMap<>();
    private final Map<String, Print> prints = new ConcurrentHashMap<>();
    private final Map<String, Agg> hopperAgg = new ConcurrentHashMap<>();
    private final Map<Material, long[]> supply = new ConcurrentHashMap<>();
    private final Deque<Flow> flows = new ArrayDeque<>();
    private final ReentrantLock flowLock = new ReentrantLock();
    private final Map<UUID, Map<Material, Integer>> openSnapshot = new ConcurrentHashMap<>();
    private final Map<UUID, String> openKey = new ConcurrentHashMap<>();
    private final AtomicLong curSeq = new AtomicLong(), cmdSeq = new AtomicLong(), hopperEvents = new AtomicLong();
    private volatile double lastSupplyDrift = 0;
    private final Set<UUID> allow = ConcurrentHashMap.newKeySet();
    private final Map<String, Deque<Long>> queryRate = new ConcurrentHashMap<>();
    private volatile boolean lockdown = false;
    private CommandMap commandMap;
    private final Set<Material> interestingBlocks = new HashSet<>();
    private final Set<Material> containerMaterials = new HashSet<>();
    private final Set<Material> oreMaterials = new HashSet<>();
    private final Set<Material> stoneMaterials = new HashSet<>();
    private final Set<Material> infraMaterials = new HashSet<>();
    private final Set<Material> conservationContainers = EnumSet.of(Material.CHEST, Material.TRAPPED_CHEST,
            Material.BARREL, Material.HOPPER, Material.DROPPER, Material.DISPENSER, Material.ENDER_CHEST);
    static Set<Material> oreStatic = new HashSet<>();
    private final AtomicBoolean sessionsDirty = new AtomicBoolean(false), indexDirty = new AtomicBoolean(true);
    private final AtomicLong dropped = new AtomicLong(), detections = new AtomicLong(), eventsSeen = new AtomicLong();
    private volatile Instant lastTickAt = Instant.EPOCH, enabledAt = Instant.now();
    private volatile String schedulerMode = "none";
    private volatile int effectiveCoordInterval = 60;
    private volatile boolean degraded = false;
    private Config cfg = new Config();
    private LogManager logs;
    private ThreadPoolExecutor io, scanExec;
    private int tickId = -1;
    private long tickCounter = 0;
    @Override public void onEnable() {
        enabledAt = Instant.now();
        File df = getDataFolder();
        if (!df.exists() && !df.mkdirs()) { getLogger().severe("Cannot create data folder: " + df); return; }
        cfg = Config.load(df, getLogger());
        logs = new LogManager(this, cfg);
        logs.init();
        io = pool("Panopticon-IO", cfg.ioQueueCapacity);
        scanExec = pool("Panopticon-Scan", 512);
        initSets(); initCurrency(); initSecurity(); resolveCommandMap();
        loadState();
        for (String f : LogManager.ALL) logs.ensureExists(f, logs.header(f));
        getServer().getPluginManager().registerEvents(this, this);
        Cmd cmd = new Cmd();
        var pc = getCommand("panopticon");
        if (pc != null) { pc.setExecutor(cmd); pc.setTabCompleter(cmd); }
        else getLogger().severe("Command 'panopticon' missing from plugin.yml.");
        for (Player p : Bukkit.getOnlinePlayers()) bootstrap(p);
        startTick();
        powerUp();
        getLogger().info("PANOPTICON v" + VERSION + " ONLINE | " + VENDOR + " | currency=" + currency.size()
                + " detectors=14 | subjects=" + sessions.size() + " | scheduler=" + schedulerMode);
    }
    @Override public void onDisable() {
        if (tickId != -1) { try { getServer().getScheduler().cancelTask(tickId); } catch (Throwable ignored) {} tickId = -1; }
        try { flushHoppers(); } catch (Throwable ignored) {}
        try { flushInternal(); } catch (Throwable t) { getLogger().warning("final flush: " + t); }
        try { economyReport(null); } catch (Throwable ignored) {}
        saveState();
        try { logs.closeAll(); } catch (Throwable ignored) {}
        shutdown(io); shutdown(scanExec); io = null; scanExec = null;
        powerDown();
        live.clear(); sessions.clear(); heat.clear(); detect.clear(); holdings.clear();
        getLogger().info("PANOPTICON OFFLINE â€” " + VENDOR);
    }
    private void shutdown(ThreadPoolExecutor e) {
        if (e == null) return;
        e.shutdown();
        try { e.awaitTermination(5, TimeUnit.SECONDS); } catch (InterruptedException ie) { Thread.currentThread().interrupt(); }
    }
    private ThreadPoolExecutor pool(String name, int cap) {
        return new ThreadPoolExecutor(1, 1, 0L, TimeUnit.MILLISECONDS, new LinkedBlockingQueue<>(Math.max(64, cap)),
                r -> { Thread t = new Thread(r, name); t.setDaemon(true); return t; }, new ThreadPoolExecutor.AbortPolicy());
    }
    private synchronized ExecutorService ioAlive() { if (io == null || io.isShutdown()) io = pool("Panopticon-IO", cfg.ioQueueCapacity); return io; }
    private void submitIo(Runnable r) { try { ioAlive().execute(r); } catch (RejectedExecutionException e) { dropped.incrementAndGet(); } }
    private void submitScan(Runnable r) { try { if (scanExec != null && !scanExec.isShutdown()) scanExec.execute(r); } catch (RejectedExecutionException ignored) {} }
    private void startTick() {
        try {
            tickId = getServer().getScheduler().scheduleSyncRepeatingTask(this, this::tick, 20L, 20L);
            schedulerMode = tickId != -1 ? "bukkit-sync(id=" + tickId + ")" : "FAILED";
        } catch (Throwable t) { schedulerMode = "FAILED"; getLogger().severe("scheduler: " + t.getMessage()); }
    }
    private void resolveCommandMap() {
        try {
            var m = Bukkit.getServer().getClass().getMethod("getCommandMap");
            Object cm = m.invoke(Bukkit.getServer());
            if (cm instanceof CommandMap c) commandMap = c;
        } catch (Throwable t) { commandMap = null; }
    }
    private void initSecurity() {
        allow.clear();
        for (String s : cfg.security.adminUuids) { try { allow.add(UUID.fromString(s.trim())); } catch (Throwable ignored) {} }
        lockdown = cfg.security.lockdownOnStart;
    }
    private void tick() {
        lastTickAt = Instant.now(); tickCounter++;
        int flushEvery = Math.max(1, cfg.liveFlushIntervalSeconds);
        effectiveCoordInterval = Math.max(5, cfg.coordIntervalSeconds);
        perfGuard();
        try { if (cfg.logLive) sample(); } catch (Throwable t) { getLogger().warning("sample: " + t); }
        try { pumpScans(); } catch (Throwable t) { getLogger().warning("scan: " + t); }
        if (tickCounter % Math.max(2, cfg.currency.hopperFlushSeconds) == 0) flushHoppers();
        if (tickCounter % flushEvery == 0) { submitIo(this::flushInternal); submitIo(() -> logs.flushWriters()); }
        if (tickCounter % effectiveCoordInterval == 0) { try { if (cfg.logCoords) coordDump(); } catch (Throwable t) { getLogger().warning("coord: " + t); } }
        if (tickCounter % Math.max(30, cfg.sessionPersistIntervalSeconds) == 0 && sessionsDirty.get()) saveState();
        if (tickCounter % 300 == 0) submitIo(() -> logs.rotateIfNeeded());
        if (cfg.currency.enabled && tickCounter % Math.max(60, cfg.currency.reportIntervalMinutes * 60L) == 0) economyReport(null);
    }
    private void perfGuard() {
        if (!cfg.perf.adaptiveGuard) return;
        double tps = Bukkit.getTPS()[0];
        boolean was = degraded;
        if (!degraded && tps < cfg.perf.tpsFloor) degraded = true;
        else if (degraded && tps > cfg.perf.tpsFloor + 2) degraded = false;
        if (was != degraded) {
            String msg = degraded ? String.format("DEGRADED tps=%.2f floor=%.2f â€” throttles x%d, scan budget=1", tps, cfg.perf.tpsFloor, cfg.perf.degradeMultiplier)
                    : String.format("RECOVERED tps=%.2f â€” full fidelity restored", tps);
            if (cfg.perf.logPerformance) logs.append(LogManager.PERFORMANCE, Log.line(ts(Instant.now()), "PERF", degraded ? "WARN" : "INFO", "system", msg, Instant.now()));
            getLogger().info("performance guard: " + msg);
        }
    }
    private int throttle(int base) { return degraded ? base * Math.max(1, cfg.perf.degradeMultiplier) : base; }
    private void sample() {
        var players = Bukkit.getOnlinePlayers();
        if (players.isEmpty()) return;
        Instant now = Instant.now();
        for (Player p : players) {
            try {
                LiveState ls = liveOf(p);
                Location loc = p.getLocation();
                World w = loc.getWorld(); if (w == null) continue;
                String dim = w.getName();
                boolean same = ls.lastPos != null && w.equals(ls.lastPos.getWorld());
                double moved = same ? loc.distance(ls.lastPos) : 0;
                boolean dimChanged = ls.lastDim != null && !ls.lastDim.equals(dim);
                synchronized (ls.ring) {
                    ls.ring.addLast(new PosSample(now, loc.clone(), dim));
                    while (ls.ring.size() > Math.max(50, cfg.liveHistoryCap)) ls.ring.removeFirst();
                }
                ls.sampleCount++;
                long since = ls.lastFileWrite == null ? Long.MAX_VALUE : Duration.between(ls.lastFileWrite, now).toSeconds();
                if (moved > 0.01 || dimChanged || since >= throttle(cfg.liveIdleHeartbeatSeconds)) {
                    ls.appendPos(Log.pos(ts(now), ls.name, loc.getX(), loc.getY(), loc.getZ(), dim, moved));
                    ls.lastFileWrite = now;
                }
                alerts(ls, loc, dim, moved, now);
                if (cfg.detectMovement) movement(p, ls, loc, moved, same, now);
                if (cfg.detectFarms) farm(p, ls, loc, now);
                cps(p, ls, now);
                ls.lastPos = loc.clone(); ls.lastDim = dim; ls.lastSeen = now; ls.metaDirty = true;
            } catch (Throwable t) { getLogger().warning("sample " + p.getName() + ": " + t.getMessage()); }
        }
    }
    private void alerts(LiveState ls, Location loc, String dim, double moved, Instant now) {
        if (!cfg.alertsEnabled) return;
        if (cfg.alertCooldownSeconds > 0 && ls.lastAlertAt != null && Duration.between(ls.lastAlertAt, now).toSeconds() < cfg.alertCooldownSeconds) return;
        World w = loc.getWorld();
        List<String> trig = new ArrayList<>(3);
        if (moved > cfg.alertSpeedBlocksPerSecond) trig.add("SPEED " + String.format("%.1f b/s", moved));
        if (w != null && (loc.getY() < w.getMinHeight() || loc.getY() >= w.getMaxHeight())) trig.add("OOB_Y " + String.format("%.1f", loc.getY()));
        if (!cfg.alertAllowedDims.isEmpty() && !cfg.alertAllowedDims.contains(dim)) trig.add("DIM " + dim);
        if (trig.isEmpty()) return;
        ls.lastAlertAt = now;
        for (String t : trig) {
            String line = Log.line(ts(now), "ALERT", "HIGH", ls.name, t + " " + Log.at(loc), now);
            ls.appendEvent(line);
            if (cfg.logAlerts) logs.append(LogManager.ALERTS, line);
        }
    }
    private void movement(Player p, LiveState ls, Location loc, double moved, boolean same, Instant now) {
        Detect d = detectOf(p);
        if (same && moved > 0.05) {
            double dx = loc.getX() - d.mx, dz = loc.getZ() - d.mz, len = Math.hypot(dx, dz);
            if (len > 0.001) {
                d.pushDir(dx / len, dz / len, cfg.movementWindow);
                d.pushDelta(dx, dz, cfg.movementWindow);
                double var = d.dirVariance();
                boolean mounted = p.isInsideVehicle() || p.isGliding();
                if (!mounted && var >= 0 && var < cfg.movementStraightVariance && moved > cfg.movementStraightMinSpeed
                        && d.dirCount() >= Math.max(6, cfg.movementWindow / 2))
                    flag(p, ls, "MOVEMENT", "STRAIGHT_LINE", "HIGH", String.format("variance=%.4f speed=%.2f b/s samples=%d %s", var, moved, d.dirCount(), Log.at(loc)), now, LogManager.MOVEMENT);
                int rep = d.repeatCount(cfg.movementRepeatDeltaTolerance);
                if (rep >= cfg.movementRepeatCount) {
                    flag(p, ls, "MOVEMENT", "REPEATED_DELTA", "HIGH", String.format("identical deltas=%d (dx=%.3f dz=%.3f) %s", rep, dx, dz, Log.at(loc)), now, LogManager.MOVEMENT);
                    d.clearDeltas();
                }
                double accel = Math.abs(moved - d.lastSpeed);
                if (!mounted && accel > cfg.movementMaxAcceleration)
                    flag(p, ls, "MOVEMENT", "ACCELERATION", "HIGH", String.format("delta-speed=%.2f (%.2f -> %.2f) %s", accel, d.lastSpeed, moved, Log.at(loc)), now, LogManager.MOVEMENT);
                d.lastSpeed = moved;
            }
            double dy = loc.getY() - d.my;
            if (dy < -0.2) d.fall += -dy; else if (dy > 0.2) d.fall = 0;
            if (d.fall >= cfg.movementNoFallDistance && now.toEpochMilli() - d.lastHurtAt > 1200) {
                flag(p, ls, "MOVEMENT", "NOFALL", "MED", String.format("fell=%.1f blocks without damage %s", d.fall, Log.at(loc)), now, LogManager.MOVEMENT);
                d.fall = 0;
            }
        }
        d.mx = loc.getX(); d.my = loc.getY(); d.mz = loc.getZ();
        if (d.kbCheckAt > 0 && now.toEpochMilli() >= d.kbCheckAt) {
            double disp = Math.hypot(loc.getX() - d.kbX, loc.getZ() - d.kbZ);
            if (disp < cfg.movementNoKnockbackDelta)
                flag(p, ls, "MOVEMENT", "NO_KNOCKBACK", "MED", String.format("displacement=%.4f after damage %s", disp, Log.at(loc)), now, LogManager.MOVEMENT);
            d.kbCheckAt = 0;
        }
    }
    private void farm(Player p, LiveState ls, Location loc, Instant now) {
        Detect d = detectOf(p);
        d.trimActions(now.toEpochMilli() - cfg.farmWindowSeconds * 1000L);
        if (d.actionCount() < cfg.farmMinActions) return;
        double radius = d.actionRadius();
        if (radius > cfg.farmStationaryRadius) return;
        double sd = d.intervalStddev();
        if (sd >= 0 && sd <= cfg.farmIntervalStddevMs) {
            flag(p, ls, "FARM", "AUTOMATED_PATTERN", "HIGH", String.format("actions=%d radius=%.2f interval-sd=%.0fms mean=%.0fms %s",
                    d.actionCount(), radius, sd, d.intervalMean(), Log.at(loc)), now, LogManager.FARMS);
            d.clearActions();
        }
    }
    private void cps(Player p, LiveState ls, Instant now) {
        Heat h = heat.get(p.getUniqueId()); if (h == null) return;
        int c = h.swings; h.swings = 0;
        int rate = h.cmds; h.cmds = 0;
        SessionRecord r = sessions.get(p.getUniqueId());
        if (r != null) { r.swings += c; r.cpsPeak = Math.max(r.cpsPeak, c); }
        detectOf(p).swingWindow += c;
        if (cfg.logCps && cfg.alertsEnabled && c > cfg.cpsAlertThreshold)
            flag(p, ls, "ALERT", "CPS", "MED", c + " swings/s " + Log.at(p.getLocation()), now, LogManager.ALERTS);
        if (cfg.alertsEnabled && rate > cfg.cmdRateAlertThreshold)
            flag(p, ls, "ALERT", "CMD_RATE", "MED", rate + " commands/s", now, LogManager.ALERTS);
    }
    private void flag(Player p, LiveState ls, String channel, String code, String level, String detail, Instant now, String file) {
        Detect d = detectOf(p);
        long t = now.toEpochMilli();
        Long last = d.cooldowns.get(code);
        if (last != null && t - last < cfg.detectorCooldownSeconds * 1000L) return;
        d.cooldowns.put(code, t);
        SessionRecord r = sessionOf(p);
        r.anomalyCounts.merge(code, 1, Integer::sum);
        r.detections++;
        sessionsDirty.set(true);
        detections.incrementAndGet();
        String line = Log.line(ts(now), channel, level, p.getName(), code + " â”‚ " + detail, now);
        if (ls == null) ls = liveOf(p);
        ls.appendEvent(line);
        logs.append(file, line);
        logs.append(LogManager.DETECTIONS, line);
        if (cfg.logAlerts && level.equals("HIGH")) logs.append(LogManager.ALERTS, line);
    }
    private void initCurrency() {
        values.clear(); currency.clear();
        for (var e : cfg.currency.values.entrySet()) {
            Material m = Material.matchMaterial(e.getKey());
            if (m == null) continue;
            values.put(m, e.getValue()); currency.add(m);
        }
        for (Material m : Material.values()) {
            String n = m.name();
            if (n.startsWith("RAW_") || n.endsWith("_INGOT") || n.endsWith("_ORE") || n.equals("ANCIENT_DEBRIS")
                    || n.equals("NETHERITE_SCRAP") || n.equals("EMERALD") || n.equals("DIAMOND")
                    || n.equals("LAPIS_LAZULI") || n.equals("QUARTZ") || n.equals("AMETHYST_SHARD")
                    || n.equals("COAL") || n.equals("REDSTONE") || n.equals("GOLD_NUGGET") || n.equals("IRON_NUGGET")) {
                currency.add(m);
                values.putIfAbsent(m, 0.1);
            }
        }
        getLogger().info("currency intelligence: " + currency.size() + " tracked materials, base unit " + cfg.currency.baseUnit);
    }
    private boolean isCur(Material m) { return cfg.currency.enabled && currency.contains(m); }
    private double val(Material m, int amount) { Double v = values.get(m); return v == null ? 0 : v * amount; }
    private static String g(double v) { return String.format(Locale.ROOT, "%.2fg", v); }
    
    private Map<Material, Integer> census(Inventory inv) {
        Map<Material, Integer> out = new EnumMap<>(Material.class);
        if (inv == null) return out;
        for (ItemStack st : inv.getContents()) addCensus(out, st, 0);
        return out;
    }
    private void addCensus(Map<Material, Integer> out, ItemStack st, int depth) {
        if (st == null || st.getType().isAir()) return;
        if (isCur(st.getType())) out.merge(st.getType(), st.getAmount(), Integer::sum);
        if (cfg.currency.trackNestedContainers && depth < 3 && st.getItemMeta() instanceof BlockStateMeta bsm) {
            try {
                if (bsm.getBlockState() instanceof Container c) {
                    for (ItemStack inner : c.getInventory().getContents()) addCensus(out, inner, depth + 1);
                    if (isCur(st.getType())) out.merge(st.getType(), st.getAmount(), Integer::sum);
                }
            } catch (Throwable ignored) {}
        }
    }
    private double wealth(Map<Material, Integer> counts) {
        double v = 0;
        for (var e : counts.entrySet()) v += val(e.getKey(), e.getValue());
        return v;
    }
    private Map<Material, Integer> playerCensus(Player p) {
        Map<Material, Integer> out = census(p.getInventory());
        for (var e : census(p.getEnderChest()).entrySet()) out.merge(e.getKey(), e.getValue(), Integer::sum);
        return out;
    }
    
    private void cur(UUID actorId, String actorName, String counterparty, Material m, int amount, boolean in,
                     String channel, Location loc, String note) {
        if (!isCur(m) || amount <= 0) return;
        Instant now = Instant.now();
        double v = val(m, amount);
        long seq = curSeq.incrementAndGet();
        if (actorId != null) {
            Map<Material, Integer> w = in ? winIn.computeIfAbsent(actorId, k -> new EnumMap<>(Material.class))
                    : winOut.computeIfAbsent(actorId, k -> new EnumMap<>(Material.class));
            synchronized (w) { w.merge(m, amount, Integer::sum); }
            SessionRecord r = sessions.get(actorId);
            if (r == null) { Player p = Bukkit.getPlayer(actorId); if (p != null) r = sessionOf(p); }
            if (r != null) {
                if (in) { r.currencyInUnits += amount; r.currencyInGold += v; } else { r.currencyOutUnits += amount; r.currencyOutGold += v; }
                r.channelCounts.merge(channel, 1, Integer::sum);
                sessionsDirty.set(true);
            }
        }
        boolean source = channel.equals("ORE_DROP") || channel.equals("MOB_DROP") || channel.equals("LOOT")
                || channel.equals("TRADE_RESULT") || channel.equals("BARTER_DROP") || channel.equals("CRAFT") || channel.equals("SMELT");
        boolean sink = channel.equals("DESPAWN") || channel.equals("EXPLOSION") || channel.equals("TRADE_COST")
                || channel.equals("BARTER_COST") || channel.equals("CONSUME") || channel.equals("VOID");
        if (source || sink) {
            long[] s = supply.computeIfAbsent(m, k -> new long[2]);
            synchronized (s) { if (source) s[0] += amount; else s[1] += amount; }
        }
        flowLock.lock();
        try {
            flows.addLast(new Flow(now.toEpochMilli(), actorId, actorName, counterparty, m, amount, in, channel,
                    loc == null ? "-" : Log.coord(loc), loc == null || loc.getWorld() == null ? "-" : loc.getWorld().getName(), v));
            while (flows.size() > Math.max(256, cfg.currency.flowLedgerCap)) flows.removeFirst();
        } finally { flowLock.unlock(); }
        if (cfg.currency.logEveryTransfer || v >= 8.0 || channel.equals("LOOT") || channel.equals("DESPAWN")) {
            String line = String.format("[%s] [%-11s] [%-4s] %-16s â”‚ #%06d %s%dx %-26s %-11s â”‚ %-14s â”‚ %s%s",
                    ts(now), "CURRENCY", v >= 64 ? "HIGH" : "INFO", actorName == null ? "world" : actorName,
                    seq, in ? "+" : "-", amount, low(m), g(v), channel,
                    loc == null ? "-" : Log.coord(loc),
                    (counterparty == null || counterparty.isEmpty() ? "" : " â‡„ " + counterparty) + (note == null || note.isEmpty() ? "" : " â”‚ " + note));
            logs.append(LogManager.CURRENCY, line);
        }
        if (actorId != null) {
            Player p = Bukkit.getPlayer(actorId);
            if (p != null) {
                LiveState ls = liveOf(p);
                if (v >= 8.0) ls.appendEvent(Log.line(ts(now), "CURRENCY", v >= 64 ? "HIGH" : "INFO", p.getName(),
                        (in ? "+" : "-") + amount + "x " + low(m) + " " + g(v) + " " + channel + " " + Log.at(loc), now));
                if (cfg.detectDuping()) dupeMirror(p, m, amount, in, now, loc);
            }
        }
    }
    private void cur(Player actor, Player other, Material m, int amount, boolean in, String channel, Location loc, String note) {
        cur(actor == null ? null : actor.getUniqueId(), actor == null ? "world" : actor.getName(),
                other == null ? null : other.getName(), m, amount, in, channel, loc, note);
    }
    
    private void conserve(Player p, Instant now) {
        if (!cfg.currency.enabled) return;
        Map<Material, Integer> nowCounts = playerCensus(p);
        holdings.put(p.getUniqueId(), nowCounts);
        Map<Material, Integer> prev = prevCounts.put(p.getUniqueId(), nowCounts);
        double w = wealth(nowCounts);
        SessionRecord r = sessionOf(p);
        r.wealthGold = w;
        r.wealthPeak = Math.max(r.wealthPeak, w);
        if (w >= cfg.currency.wealthAlertGold && now.toEpochMilli() - r.lastWealthAlert > 300_000) {
            r.lastWealthAlert = now.toEpochMilli();
            flag(p, null, "CURRENCY", "HIGH_NET_WORTH", "MED", String.format("net worth %s (threshold %s) %s", g(w), g(cfg.currency.wealthAlertGold), Log.at(p.getLocation())), now, LogManager.ECONOMY);
        }
        if (prev == null) { winIn.remove(p.getUniqueId()); winOut.remove(p.getUniqueId()); return; }
        Map<Material, Integer> in = winIn.remove(p.getUniqueId()), out = winOut.remove(p.getUniqueId());
        Set<Material> keys = new HashSet<>(nowCounts.keySet()); keys.addAll(prev.keySet());
        for (Material m : keys) {
            int actual = nowCounts.getOrDefault(m, 0) - prev.getOrDefault(m, 0);
            int explained = (in == null ? 0 : in.getOrDefault(m, 0)) - (out == null ? 0 : out.getOrDefault(m, 0));
            int residual = actual - explained;
            if (residual == 0) continue;
            double rv = val(m, Math.abs(residual));
            if (rv < cfg.currency.unexplainedGoldThreshold) continue;
            if (residual > 0)
                flag(p, null, "DUPE", "UNEXPLAINED_SURPLUS", "HIGH", String.format("%+dx %s (%s) actual=%+d ledger=%+d residual=%+d %s",
                        residual, low(m), g(rv), actual, explained, residual, Log.at(p.getLocation())), now, LogManager.DUPING);
            else
                flag(p, null, "ECONOMY", "UNEXPLAINED_DEFICIT", "MED", String.format("%+dx %s (%s) actual=%+d ledger=%+d residual=%+d %s",
                        residual, low(m), g(rv), actual, explained, residual, Log.at(p.getLocation())), now, LogManager.ECONOMY);
        }
        sessionsDirty.set(true);
    }
    
    private void stashOpen(Player p, Inventory top) {
        if (!cfg.dupe.containerConservation || top == null) return;
        Location l = top.getLocation();
        if (l == null || l.getWorld() == null) return;
        if (!conservationContainers.contains(l.getBlock().getType())) return;
        openSnapshot.put(p.getUniqueId(), playerCensus(p));
        String key = key(l);
        openKey.put(p.getUniqueId(), key);
        Stash s = stashes.computeIfAbsent(key, k -> new Stash(k, l));
        s.contents = census(top);
        s.value = wealth(s.contents);
        s.lastSeen = Instant.now();
        s.lastOwner = p.getName();
    }
    private void stashClose(Player p, Inventory top) {
        String key = openKey.remove(p.getUniqueId());
        Map<Material, Integer> before = openSnapshot.remove(p.getUniqueId());
        if (key == null || before == null || top == null) { conserve(p, Instant.now()); return; }
        Instant now = Instant.now();
        Location l = top.getLocation();
        Stash s = stashes.get(key);
        if (s == null) { conserve(p, now); return; }
        if (top.getViewers().size() > 1) { s.contents = census(top); s.value = wealth(s.contents); conserve(p, now); return; }
        Map<Material, Integer> after = census(top);
        Map<Material, Integer> nowP = playerCensus(p);
        Set<Material> keys = new HashSet<>(after.keySet()); keys.addAll(s.contents.keySet());
        for (Material m : keys) {
            int cDelta = after.getOrDefault(m, 0) - s.contents.getOrDefault(m, 0);
            int pDelta = nowP.getOrDefault(m, 0) - before.getOrDefault(m, 0);
            if (cDelta > 0 && pDelta >= 0 && val(m, cDelta) >= cfg.dupe.containerMinGold)
                flag(p, null, "DUPE", "CONTAINER_SURPLUS", "HIGH", String.format("container +%dx %s (%s) while player %+d @ %s",
                        cDelta, low(m), g(val(m, cDelta)), pDelta, key), now, LogManager.DUPING);
            if (cDelta < 0 && pDelta <= 0 && val(m, -cDelta) >= cfg.dupe.containerMinGold)
                flag(p, null, "DUPE", "CONTAINER_VANISH", "HIGH", String.format("container %dx %s (%s) while player %+d @ %s",
                        cDelta, low(m), g(val(m, -cDelta)), pDelta, key), now, LogManager.DUPING);
        }
        s.contents = after; s.value = wealth(after); s.lastSeen = now; s.lastOwner = p.getName();
        if (s.value >= cfg.currency.stashAlertGold)
            logs.append(LogManager.ECONOMY, Log.line(ts(now), "STASH", "MED", p.getName(),
                    String.format("stash %s @ %s (%s)", g(s.value), key, s.summary()), now));
        conserve(p, now);
    }
    
    private String fingerprint(ItemStack st) {
        if (st == null || st.getType().isAir()) return null;
        ItemMeta meta = st.getItemMeta();
        if (meta == null) return null;
        StringBuilder sb = new StringBuilder(st.getType().name()).append('|').append(st.getAmount());
        boolean distinct = false;
        if (meta.hasDisplayName()) { sb.append("|n=").append(PlainTextComponentSerializer.plainText().serialize(meta.displayName())); distinct = true; }
        if (meta.hasLore()) { for (var c : meta.lore()) sb.append("|l=").append(PlainTextComponentSerializer.plainText().serialize(c)); distinct = true; }
        if (!st.getEnchantments().isEmpty()) { st.getEnchantments().forEach((e, l) -> sb.append("|e=").append(e.getKey()).append(l)); distinct = true; }
        if (meta instanceof Damageable d && d.hasDamage()) { sb.append("|d=").append(d.getDamage()); distinct = true; }
        if (meta instanceof BlockStateMeta bsm) {
            try {
                if (bsm.getBlockState() instanceof Container c) {
                    StringBuilder inner = new StringBuilder();
                    for (ItemStack is : c.getInventory().getContents()) if (is != null && !is.getType().isAir()) inner.append(is.getType().name()).append('x').append(is.getAmount()).append(',');
                    if (inner.length() > 0) { sb.append("|c=").append(inner); distinct = true; }
                }
            } catch (Throwable ignored) {}
        }
        if (!distinct) return null;
        return sha(sb.toString()).substring(0, 16);
    }
    private void cloneCheck(Player p, ItemStack st, Location loc) {
        if (!cfg.dupe.cloneFingerprints) return;
        String fp = fingerprint(st);
        if (fp == null) return;
        Instant now = Instant.now();
        Print prev = prints.put(fp, new Print(fp, p.getUniqueId(), p.getName(), now.toEpochMilli(), loc == null ? "-" : Log.coord(loc), st.getType(), st.getAmount()));
        if (prev == null || prev.owner.equals(p.getUniqueId())) return;
        if (now.toEpochMilli() - prev.ts > cfg.dupe.cloneWindowSeconds * 1000L) return;
        Player other = Bukkit.getPlayer(prev.owner);
        if (other == null) return;
        String detail = String.format("fingerprint=%s item=%dx %s holderA=%s@%s holderB=%s@%s dt=%.1fs",
                fp, st.getAmount(), low(st.getType()), prev.name, prev.loc, p.getName(), loc == null ? "-" : Log.coord(loc),
                (now.toEpochMilli() - prev.ts) / 1000.0);
        flag(p, null, "DUPE", "ITEM_CLONE", "HIGH", detail, now, LogManager.DUPING);
        flag(other, null, "DUPE", "ITEM_CLONE", "HIGH", detail, now, LogManager.DUPING);
    }
    private void dupeMirror(Player gainer, Material m, int amount, boolean in, Instant now, Location loc) {
        if (!in || !cfg.detectDuping()) return;
        long cut = now.toEpochMilli() - cfg.dupe.mirrorWindowSeconds * 1000L;
        LedgerEntry match = null;
        ledgerLock.lock();
        try {
            for (LedgerEntry le : ledger) {
                if (le.gain() || le.ts() < cut || le.uuid().equals(gainer.getUniqueId()) || le.mat() != m) continue;
                if (Math.abs(le.amount() - amount) > cfg.dupe.mirrorAmountTolerance) continue;
                match = le; break;
            }
        } finally { ledgerLock.unlock(); }
        if (match == null) return;
        if (detectOf(gainer).linkedRecently(match.uuid(), now.toEpochMilli())) return;
        String detail = String.format("%dx %s (%s) loser=%s(-%d @ %.0f,%.0f,%.0f) gainer=%s(+%d @ %s) dt=%.1fs no link",
                amount, low(m), g(val(m, amount)), match.name(), match.amount(), match.x(), match.y(), match.z(),
                gainer.getName(), amount, loc == null ? "-" : Log.coord(loc), (now.toEpochMilli() - match.ts()) / 1000.0);
        flag(gainer, null, "DUPE", "MIRRORED_TRANSFER", "HIGH", detail, now, LogManager.DUPING);
        Player o = Bukkit.getPlayer(match.uuid());
        if (o != null) flag(o, null, "DUPE", "MIRRORED_TRANSFER", "HIGH", detail, now, LogManager.DUPING);
    }
    private void ledgerAdd(Player p, Material m, int amount, boolean gain, Location l) {
        if (!cfg.detectDuping() || !isCur(m)) return;
        ledgerLock.lock();
        try {
            ledger.addLast(new LedgerEntry(p.getUniqueId(), p.getName(), m, amount, System.currentTimeMillis(),
                    l.getX(), l.getY(), l.getZ(), gain));
            while (ledger.size() > Math.max(128, cfg.dupe.ledgerCap)) ledger.removeFirst();
        } finally { ledgerLock.unlock(); }
    }
    private void link(Player a, Player b) {
        long t = System.currentTimeMillis();
        detectOf(a).link(b.getUniqueId(), t); detectOf(b).link(a.getUniqueId(), t);
    }
    private void hopper(Inventory src, Inventory dst, ItemStack item) {
        if (!isCur(item.getType())) return;
        hopperEvents.incrementAndGet();
        String s = invId(src), d = invId(dst);
        String k = s + ">" + d + ">" + item.getType().name();
        Agg a = hopperAgg.compute(k, (kk, v) -> {
            Agg x = v == null ? new Agg(s, d, item.getType()) : v;
            x.amount += item.getAmount(); x.count++; x.last = System.currentTimeMillis();
            return x;
        });
        if (item.getAmount() >= cfg.currency.hopperSignificantAmount || val(item.getType(), item.getAmount()) >= 32)
            cur((UUID) null, "infrastructure", null, item.getType(), item.getAmount(), true, "HOPPER",
                    src.getLocation() == null ? null : src.getLocation(), s + " â†’ " + d);
        if (hopperAgg.size() > cfg.currency.hopperAggCap) flushHoppers();
        if (a.count > 100000) flushHoppers();
    }
    private void flushHoppers() {
        if (hopperAgg.isEmpty()) return;
        List<Agg> snapshot = new ArrayList<>(hopperAgg.values());
        hopperAgg.clear();
        submitIo(() -> {
            Instant now = Instant.now();
            for (Agg a : snapshot) {
                if (a.amount <= 0) continue;
                logs.append(LogManager.CURRENCY, String.format("[%s] [%-11s] [%-4s] %-16s â”‚ %dx %-26s %-11s â”‚ %-14s â”‚ %s â†’ %s (%d transfers)",
                        ts(now), "FLOW", "INFO", "infrastructure", a.amount, low(a.mat), g(val(a.mat, a.amount)), "HOPPER_AGG", a.src, a.dst, a.count));
                long[] s = supply.computeIfAbsent(a.mat, k -> new long[2]);
                synchronized (s) {  }
            }
        });
    }
    private String invId(Inventory inv) {
        if (inv == null) return "?";
        Location l = inv.getLocation();
        if (l != null) return key(l);
        InventoryHolder h = inv.getHolder();
        if (h instanceof Player p) return "player:" + p.getName();
        if (h instanceof org.bukkit.entity.Entity e) return "entity:" + e.getType().name().toLowerCase(Locale.ROOT) + ":" + e.getUniqueId().toString().substring(0, 8);
        return inv.getType().name().toLowerCase(Locale.ROOT);
    }
    private static String key(Location l) { return l.getWorld().getName() + "|" + l.getBlockX() + "|" + l.getBlockY() + "|" + l.getBlockZ(); }
    private void economyReport(CommandSender to) {
        Instant now = Instant.now();
        StringBuilder sb = new StringBuilder(Log.section("ECONOMIC INTELLIGENCE Â· " + ts(now))).append('\n');
        double created = 0, destroyed = 0;
        sb.append(String.format("  %-28s %12s %12s %12s %12s%n", "MATERIAL", "CREATED", "DESTROYED", "NET", "VALUE(g)"));
        sb.append("  ").append("â”€".repeat(84)).append('\n');
        List<Map.Entry<Material, long[]>> rows = new ArrayList<>(supply.entrySet());
        rows.sort((a, b) -> Double.compare(val(b.getKey(), (int) (b.getValue()[0] - b.getValue()[1])), val(a.getKey(), (int) (a.getValue()[0] - a.getValue()[1]))));
        for (var e : rows) {
            long c = e.getValue()[0], d = e.getValue()[1];
            created += val(e.getKey(), (int) c); destroyed += val(e.getKey(), (int) d);
            sb.append(String.format("  %-28s %12d %12d %12d %12.2f%n", low(e.getKey()), c, d, c - d, val(e.getKey(), (int) (c - d))));
        }
        double held = 0, stashed = 0;
        for (var m : holdings.values()) held += wealth(m);
        for (Stash s : stashes.values()) stashed += s.value;
        lastSupplyDrift = (created - destroyed) - (held + stashed);
        sb.append("  ").append("â”€".repeat(84)).append('\n');
        sb.append(String.format("  created=%s  destroyed=%s  held=%s  stashed=%s  unaccounted=%s%n",
                g(created), g(destroyed), g(held), g(stashed), g(lastSupplyDrift)));
        sb.append(String.format("  hopper transfers=%d  flow records=%d  stashes tracked=%d  clones tracked=%d%n",
                hopperEvents.get(), flows.size(), stashes.size(), prints.size()));
        sb.append("  â”€â”€ richest subjects â”€â”€\n");
        sessions.values().stream().sorted(Comparator.comparingDouble((SessionRecord r) -> r.wealthGold).reversed()).limit(10)
                .forEach(r -> sb.append(String.format("    %-18s %12s  peak %12s  in %12s  out %12s%n",
                        r.name, g(r.wealthGold), g(r.wealthPeak), g(r.currencyInGold), g(r.currencyOutGold))));
        logs.append(LogManager.ECONOMY, sb.toString());
        if (Math.abs(lastSupplyDrift) >= cfg.dupe.supplyDriftAlertGold)
            logs.append(LogManager.DUPING, Log.line(ts(now), "DUPE", "HIGH", "world",
                    String.format("SUPPLY_DRIFT unaccounted=%s (created-destroyed vs observed) â€” possible duplication", g(lastSupplyDrift)), now));
        if (to != null) send(to, sb.toString());
    }
    private boolean authorize(CommandSender s, String[] args, String sub) {
        String type = s instanceof Player ? "PLAYER" : s instanceof ConsoleCommandSender ? "CONSOLE"
                : s instanceof BlockCommandSender ? "COMMAND_BLOCK" : s instanceof RemoteConsoleCommandSender ? "RCON" : "OTHER";
        boolean ok = true; String why = "OK";
        if (s instanceof BlockCommandSender && !cfg.security.allowCommandBlocks) { ok = false; why = "COMMAND_BLOCK_DENIED"; }
        else if (s instanceof RemoteConsoleCommandSender && !cfg.security.allowRcon) { ok = false; why = "RCON_DENIED"; }
        else if (s instanceof ConsoleCommandSender) ok = true;
        else if (s instanceof Player p) {
            if (!allow.isEmpty() && !allow.contains(p.getUniqueId())) { ok = false; why = "NOT_IN_ALLOWLIST"; }
            else if (lockdown && !allow.contains(p.getUniqueId())) { ok = false; why = "LOCKDOWN"; }
            else if (!p.hasPermission("panopticon.admin")) { ok = false; why = "NO_PERMISSION"; }
            else if (cfg.security.requireRootForSensitive && sensitive(sub) && !p.hasPermission("panopticon.root")) { ok = false; why = "NO_ROOT"; }
        } else ok = s.hasPermission("panopticon.admin");
        if (ok) {
            Deque<Long> q = queryRate.computeIfAbsent(s.getName(), k -> new ArrayDeque<>());
            long now = System.currentTimeMillis();
            synchronized (q) {
                while (!q.isEmpty() && now - q.peekFirst() > 60_000) q.removeFirst();
                if (q.size() >= cfg.security.queryRateLimitPerMinute) { ok = false; why = "RATE_LIMITED"; }
                else q.addLast(now);
            }
        }
        if (cfg.security.logAdminQueries && ok)
            logs.append(LogManager.AUDIT, Log.line(ts(Instant.now()), "AUDIT", "INFO", s.getName(),
                    type + " â”‚ /panopticon " + String.join(" ", args) + " â”‚ " + why, Instant.now()));
        if (!ok) {
            if (cfg.security.logDeniedAccess)
                logs.append(LogManager.SECURITY, Log.line(ts(Instant.now()), "SECURITY", "HIGH", s.getName(),
                        type + " DENIED " + why + " â”‚ /panopticon " + String.join(" ", args), Instant.now()));
            s.sendMessage(Component.text("[PANOPTICON] access denied (" + why + ")"));
        }
        return ok;
    }
    private static boolean sensitive(String sub) {
        return Set.of("ban", "unban", "export", "dump", "search", "lockdown", "audit", "clear", "purge", "reload", "economy").contains(sub);
    }
    private void commandRecord(String source, String name, String uuid, String raw, String status, Location loc, int args, int rate, boolean cancelled) {
        if (!cfg.logCommands) return;
        long seq = cmdSeq.incrementAndGet();
        Instant now = Instant.now();
        String body = raw;
        if (cfg.maxCommandLogChars > 0 && body.length() > cfg.maxCommandLogChars) body = body.substring(0, cfg.maxCommandLogChars) + "â€¦[capped]";
        String where = loc == null ? "-" : Log.coord(loc) + " " + (loc.getWorld() == null ? "?" : loc.getWorld().getName());
        String out;
        if (cfg.commandLogStyle.equalsIgnoreCase("compact")) {
            out = String.format("[%s] [#%06d] [%-7s] %-16s â”‚ %-22s â”‚ %s", ts(now), seq, source, name, status, body);
        } else {
            out = "â”Œâ”€[ CMD #" + String.format("%06d", seq) + " ]" + "â”€".repeat(72) + "\n"
                    + String.format("â”‚ %s   %s%s   SOURCE=%s", ts(now), name, uuid == null ? "" : " (" + uuid + ")", source) + "\n"
                    + String.format("â”‚ WHERE   : %s", where) + "\n"
                    + String.format("â”‚ COMMAND : %s", body) + "\n"
                    + String.format("â”‚ RESULT  : %-22s args=%-3d len=%-4d rate=%d/s cancelled=%s", status, args, raw.length(), rate, cancelled) + "\n"
                    + "â””" + "â”€".repeat(88);
        }
        logs.append(LogManager.COMMANDS, out);
    }
    private String resolve(String raw, CommandSender sender, boolean cancelled) {
        if (cancelled) return "CANCELLED_BY_PLUGIN";
        String label = raw.startsWith("/") ? raw.substring(1) : raw;
        int sp = label.indexOf(' ');
        if (sp > 0) label = label.substring(0, sp);
        label = label.toLowerCase(Locale.ROOT);
        if (label.isEmpty()) return "EMPTY";
        if (!cfg.logCommandResolution || commandMap == null) return "ENTERED";
        try {
            org.bukkit.command.Command c = commandMap.getCommand(label);
            if (c == null) return "UNKNOWN_COMMAND";
            if (!c.testPermissionSilent(sender)) return "NO_PERMISSION";
            return "DISPATCHED";
        } catch (Throwable t) { return "ENTERED"; }
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onCommand(PlayerCommandPreprocessEvent e) {
        eventsSeen.incrementAndGet();
        Player p = e.getPlayer();
        String raw = e.getMessage();
        Heat h = heatOf(p); h.cmds++;
        SessionRecord r = sessionOf(p); r.commandsExecuted++;
        String status = resolve(raw, p, e.isCancelled());
        if (status.equals("UNKNOWN_COMMAND")) { r.invalidCommands++; r.anomalyCounts.merge("INVALID_COMMAND", 1, Integer::sum); }
        if (status.equals("NO_PERMISSION")) { r.deniedCommands++; r.anomalyCounts.merge("COMMAND_DENIED", 1, Integer::sum); }
        commandRecord("PLAYER", p.getName(), p.getUniqueId().toString(), raw, status, p.getLocation(),
                raw.split(" ").length - 1, h.cmds, e.isCancelled());
        String lower = raw.toLowerCase(Locale.ROOT);
        if (lower.startsWith("/spawn") || lower.startsWith("/home") || lower.startsWith("/tpa")
                || lower.startsWith("/kill") || lower.startsWith("/warp") || lower.startsWith("/back")) combatEscape(p, "COMMAND " + lower.split(" ")[0]);
        if (cfg.logEvents) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "CMD", "INFO", p.getName(), status + " â”‚ " + raw, Instant.now()));
        if ((status.equals("UNKNOWN_COMMAND") || status.equals("NO_PERMISSION")) && cfg.alertsEnabled)
            logs.append(LogManager.SECURITY, Log.line(ts(Instant.now()), "SECURITY", "MED", p.getName(), status + " â”‚ " + raw + " " + Log.at(p.getLocation()), Instant.now()));
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onConsole(ServerCommandEvent e) {
        commandRecord("CONSOLE", e.getSender().getName(), null, e.getCommand(), resolve(e.getCommand(), e.getSender(), e.isCancelled()), null, e.getCommand().split(" ").length - 1, 0, e.isCancelled());
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onRcon(RemoteServerCommandEvent e) {
        commandRecord("RCON", e.getSender().getName(), null, e.getCommand(), resolve(e.getCommand(), e.getSender(), e.isCancelled()), null, e.getCommand().split(" ").length - 1, 0, e.isCancelled());
        if (cfg.security.logDeniedAccess) logs.append(LogManager.SECURITY, Log.line(ts(Instant.now()), "SECURITY", "MED", "rcon", "REMOTE_COMMAND â”‚ " + e.getCommand(), Instant.now()));
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onTab(AsyncTabCompleteEvent e) {
        if (!cfg.logTabComplete) return;
        CommandSender s = e.getSender();
        String uuid = s instanceof Player p ? p.getUniqueId().toString() : null;
        commandRecord(e.isCommand() ? "TYPED" : "TYPED_CHAT", s.getName(), uuid, e.getBuffer(), "TYPED_NOT_EXECUTED", null, 0, 0, false);
        if (s instanceof Player p) { SessionRecord r = sessions.get(p.getUniqueId()); if (r != null) r.tabCompletes++; }
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onCommandList(PlayerCommandSendEvent e) {
        if (!cfg.logClientCommandList) return;
        SessionRecord r = sessionOf(e.getPlayer()); r.clientCommandLists++;
        commandRecord("CLIENT", e.getPlayer().getName(), e.getPlayer().getUniqueId().toString(),
                "<command list: " + e.getCommands().size() + " entries>", "CLIENT_LIST_ADVERTISED", e.getPlayer().getLocation(), e.getCommands().size(), 0, false);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onBlockDrops(BlockDropItemEvent e) {
        if (!cfg.currency.enabled) return;
        Player p = e.getPlayer();
        Location l = e.getBlock().getLocation();
        for (Item it : e.getItems()) {
            ItemStack st = it.getItemStack();
            if (!isCur(st.getType())) continue;
            cur(p, null, st.getType(), st.getAmount(), true, "ORE_DROP", l, "from " + low(e.getBlock().getType()));
            ledgerAdd(p, st.getType(), st.getAmount(), true, l);
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onLoot(LootGenerateEvent e) {
        if (!cfg.currency.enabled) return;
        Player p = e.getEntity() instanceof Player pl ? pl : null;
        Location l = e.getEntity() == null ? null : e.getEntity().getLocation();
        String table = e.getLootTable().getKey().toString();
        for (ItemStack st : e.getLoot()) {
            if (st == null || !isCur(st.getType())) continue;
            cur(p, null, st.getType(), st.getAmount(), true, "LOOT", l, table);
            if (p != null) ledgerAdd(p, st.getType(), st.getAmount(), true, l == null ? p.getLocation() : l);
        }
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onMobDeath(EntityDeathEvent e) {
        if (!cfg.currency.enabled || e.getEntity() instanceof Player) return;
        Location l = e.getEntity().getLocation();
        Player killer = e.getEntity().getKiller();
        for (ItemStack st : e.getDrops()) {
            if (st == null || !isCur(st.getType())) continue;
            cur(killer, null, st.getType(), st.getAmount(), true, "MOB_DROP", l, low(e.getEntity().getType()));
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onEntityDrop(EntityDropItemEvent e) {
        if (!cfg.currency.enabled) return;
        ItemStack st = e.getItemDrop().getItemStack();
        if (!isCur(st.getType())) return;
        boolean piglin = e.getEntity().getType() == EntityType.PIGLIN;
        cur((UUID) null, e.getEntity().getType().name().toLowerCase(Locale.ROOT), null, st.getType(), st.getAmount(), true,
                piglin ? "BARTER_DROP" : "MOB_DROP", e.getEntity().getLocation(), null);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onItemSpawn(ItemSpawnEvent e) {
        if (!cfg.logItemLifecycle) return;
        ItemStack st = e.getEntity().getItemStack();
        if (!isCur(st.getType())) return;
        Detect d = detect.get(e.getEntity().getUniqueId());
        Location l = e.getEntity().getLocation();
        String k = st.getType().name() + ":" + st.getAmount() + ":" + l.getBlockX() + "," + l.getBlockY() + "," + l.getBlockZ();
        long now = System.currentTimeMillis();
        int n;
        synchronized (spawnSeen) {
            long[] v = spawnSeen.get(k);
            if (v == null || now - v[0] > cfg.dupe.spawnDuplicateSeconds * 1000L) { spawnSeen.put(k, new long[]{now, 1}); n = 1; }
            else { v[1]++; n = (int) v[1]; }
            if (spawnSeen.size() > 4096) spawnSeen.clear();
        }
        if (n >= cfg.dupe.spawnDuplicateCount) {
            String line = Log.line(ts(Instant.now()), "DUPE", "HIGH", "world",
                    String.format("SPAWN_DUPLICATE %dx %s x%d identical spawns in %ds @ %s", st.getAmount(), low(st.getType()), n, cfg.dupe.spawnDuplicateSeconds, Log.coord(l)), Instant.now());
            logs.append(LogManager.DUPING, line);
            logs.append(LogManager.DETECTIONS, line);
        }
    }
    private final Map<String, long[]> spawnSeen = new ConcurrentHashMap<>();
    private final Map<String, long[]> mergeSeen = new ConcurrentHashMap<>();
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onItemMerge(ItemMergeEvent e) {
        if (!cfg.dupe.enabled) return;
        ItemStack st = e.getEntity().getItemStack();
        if (!isCur(st.getType())) return;
        Location l = e.getEntity().getLocation();
        String k = st.getType().name() + ":" + (l.getBlockX() >> 4) + "," + (l.getBlockZ() >> 4);
        long now = System.currentTimeMillis();
        int n;
        synchronized (mergeSeen) {
            long[] v = mergeSeen.get(k);
            if (v == null || now - v[0] > cfg.dupe.mergeStormSeconds * 1000L) { mergeSeen.put(k, new long[]{now, 1}); n = 1; }
            else { v[1]++; n = (int) v[1]; }
            if (mergeSeen.size() > 2048) mergeSeen.clear();
        }
        if (n == cfg.dupe.mergeStormCount) {
            String line = Log.line(ts(Instant.now()), "DUPE", "HIGH", "world",
                    String.format("MERGE_STORM %d merges of %s within %ds @ %s", n, low(st.getType()), cfg.dupe.mergeStormSeconds, Log.coord(l)), Instant.now());
            logs.append(LogManager.DUPING, line);
            logs.append(LogManager.DETECTIONS, line);
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onItemDespawn(ItemDespawnEvent e) {
        ItemStack st = e.getEntity().getItemStack();
        if (!isCur(st.getType())) return;
        cur((UUID) null, "world", null, st.getType(), st.getAmount(), false, "DESPAWN", e.getEntity().getLocation(), "expired");
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onHopperMove(InventoryMoveItemEvent e) {
        if (!cfg.currency.enabled) return;
        hopper(e.getSource(), e.getDestination(), e.getItem());
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onCartPickup(InventoryPickupItemEvent e) {
        ItemStack st = e.getItem().getItemStack();
        if (!isCur(st.getType())) return;
        cur((UUID) null, "infrastructure", null, st.getType(), st.getAmount(), true, "CART_PICKUP", e.getItem().getLocation(), invId(e.getInventory()));
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onPickup(EntityPickupItemEvent e) {
        eventsSeen.incrementAndGet();
        ItemStack st = e.getItem().getItemStack();
        Location l = e.getItem().getLocation();
        if (e.getEntity() instanceof Player p) {
            if (isCur(st.getType())) {
                cur(p, null, st.getType(), st.getAmount(), true, "PICKUP", l, null);
                ledgerAdd(p, st.getType(), st.getAmount(), true, l);
                cloneCheck(p, st, l);
            }
            if (cfg.detectFarms) detectOf(p).pushAction(System.currentTimeMillis(), l.getX(), l.getY(), l.getZ());
            if (cfg.logEvents && isCur(st.getType()))
                liveOf(p).appendEvent(Log.line(ts(Instant.now()), "GAIN", "INFO", p.getName(), "+" + st.getAmount() + "x " + low(st.getType()) + " (pickup)", Instant.now()));
        } else if (isCur(st.getType())) {
            boolean piglin = e.getEntity().getType() == EntityType.PIGLIN;
            cur((UUID) null, e.getEntity().getType().name().toLowerCase(Locale.ROOT), null, st.getType(), st.getAmount(), false,
                    piglin ? "BARTER_COST" : "ENTITY_PICKUP", l, null);
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onDrop(PlayerDropItemEvent e) {
        ItemStack st = e.getItemDrop().getItemStack();
        Player p = e.getPlayer();
        Location l = p.getLocation();
        if (isCur(st.getType())) {
            cur(p, null, st.getType(), st.getAmount(), false, "DROP", l, null);
            ledgerAdd(p, st.getType(), st.getAmount(), false, l);
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onCraft(CraftItemEvent e) {
        if (!(e.getWhoClicked() instanceof Player p)) return;
        ItemStack res = e.getRecipe().getResult();
        int mult = 1;
        if (e.isShiftClick()) {
            int min = Integer.MAX_VALUE;
            for (ItemStack m : e.getInventory().getMatrix()) if (m != null && !m.getType().isAir()) min = Math.min(min, m.getAmount());
            mult = min == Integer.MAX_VALUE ? 1 : Math.max(1, min);
        }
        int out = res.getAmount() * mult;
        if (isCur(res.getType())) cur(p, null, res.getType(), out, true, "CRAFT", p.getLocation(), "x" + mult + " batch");
        for (ItemStack m : e.getInventory().getMatrix()) {
            if (m == null || !isCur(m.getType())) continue;
            cur(p, null, m.getType(), m.getAmount() * mult, false, "CRAFT", p.getLocation(), "ingredient");
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onFurnace(FurnaceExtractEvent e) {
        if (isCur(e.getItemType())) cur(e.getPlayer(), null, e.getItemType(), e.getItemAmount(), true, "SMELT", e.getBlock().getLocation(), null);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onTrade(PlayerTradeEvent e) {
        Player p = e.getPlayer();
        ItemStack res = e.getTrade().getResult();
        sessionOf(p).trades++;
        if (isCur(res.getType())) cur(p, null, res.getType(), res.getAmount(), true, "TRADE_RESULT", p.getLocation(), low(e.getVillager().getType()));
        for (ItemStack cost : e.getTrade().getIngredients()) {
            if (cost == null || !isCur(cost.getType())) continue;
            cur(p, null, cost.getType(), cost.getAmount(), false, "TRADE_COST", p.getLocation(), low(e.getVillager().getType()));
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onPurchase(PlayerPurchaseEvent e) {
        if (e instanceof PlayerTradeEvent) return;
        Player p = e.getPlayer(); ItemStack res = e.getTrade().getResult();
        sessionOf(p).trades++;
        if (isCur(res.getType())) cur(p, null, res.getType(), res.getAmount(), true, "TRADE_RESULT", p.getLocation(), "merchant");
        for (ItemStack cost : e.getTrade().getIngredients()) {
            if (cost == null || !isCur(cost.getType())) continue;
            cur(p, null, cost.getType(), cost.getAmount(), false, "TRADE_COST", p.getLocation(), "merchant");
        }
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onInvClick(InventoryClickEvent e) {
        if (!(e.getWhoClicked() instanceof Player p)) return;
        ItemStack cur1 = e.getCurrentItem(), cursor = e.getCursor();
        boolean a = cur1 != null && isCur(cur1.getType());
        boolean b = cursor != null && isCur(cursor.getType());
        if (!a && !b) return;
        ItemStack subj = a ? cur1 : cursor;
        Inventory top = e.getInventory();
        Location l = top.getLocation();
        boolean toContainer = e.getClickedInventory() == top;
        String channel = toContainer ? "CONTAINER_IN" : "CONTAINER_OUT";
        int amount = subj.getAmount();
        if (e.getAction() == InventoryAction.MOVE_TO_OTHER_INVENTORY) channel = toContainer ? "CONTAINER_OUT" : "CONTAINER_IN";
        cur(p, null, subj.getType(), amount, !toContainer, channel, l == null ? p.getLocation() : l,
                e.getAction() + " slot=" + e.getRawSlot() + " " + invId(top));
        ledgerAdd(p, subj.getType(), amount, !toContainer, l == null ? p.getLocation() : l);
        cloneCheck(p, subj, l == null ? p.getLocation() : l);
        detectOf(p).lastContainerAt = System.currentTimeMillis();
        sessionOf(p).containerTransfers++;
        Player other = null;
        for (HumanEntity he : top.getViewers()) if (he instanceof Player q && q != p) other = q;
        if (other != null) link(p, other);
        if (cfg.containerTransferAlert && cfg.logAlerts && val(subj.getType(), amount) >= 32)
            logs.append(LogManager.ALERTS, Log.line(ts(Instant.now()), "XFER", "MED", p.getName(),
                    amount + "x " + low(subj.getType()) + " " + g(val(subj.getType(), amount)) + " " + channel + " @ " + (l == null ? "?" : key(l)), Instant.now()));
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onInvDrag(InventoryDragEvent e) {
        if (!(e.getWhoClicked() instanceof Player p)) return;
        Inventory top = e.getInventory();
        Location l = top.getLocation();
        Map<Material, Integer> toTop = new EnumMap<>(Material.class), toBottom = new EnumMap<>(Material.class);
        for (var en : e.getNewItems().entrySet()) {
            ItemStack st = en.getValue();
            if (st == null || !isCur(st.getType())) continue;
            (en.getKey() < top.getSize() ? toTop : toBottom).merge(st.getType(), st.getAmount(), Integer::sum);
        }
        for (var en : toTop.entrySet()) cur(p, null, en.getKey(), en.getValue(), false, "CONTAINER_IN", l == null ? p.getLocation() : l, "drag " + invId(top));
        for (var en : toBottom.entrySet()) cur(p, null, en.getKey(), en.getValue(), true, "CONTAINER_OUT", l == null ? p.getLocation() : l, "drag " + invId(top));
        if (!toTop.isEmpty() || !toBottom.isEmpty()) detectOf(p).lastContainerAt = System.currentTimeMillis();
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onInvOpen(InventoryOpenEvent e) {
        if (!(e.getPlayer() instanceof Player p)) return;
        Inventory top = e.getInventory();
        Location l = top.getLocation();
        stashOpen(p, top);
        if (l == null || l.getWorld() == null) return;
        Block b = l.getBlock();
        if (!containerMaterials.contains(b.getType())) return;
        Instant now = Instant.now();
        ContainerInfo ci = containers.computeIfAbsent(key(l), k -> new ContainerInfo(key(l), l.getWorld().getName(), l, b.getType()));
        if (ci.firstOpener == null) { ci.firstOpener = p.getUniqueId(); ci.firstName = p.getName(); }
        ci.lastOpener = p.getUniqueId(); ci.lastName = p.getName(); ci.lastOpenAt = now; ci.openCount++;
        detectOf(p).lastContainerAt = System.currentTimeMillis();
        if (cfg.logEvents) liveOf(p).appendEvent(Log.line(ts(now), "OPEN_CONTAINER", "INFO", p.getName(), low(b.getType()) + " " + Log.at(l), now));
        if (watched.contains(p.getUniqueId()) && cfg.logAlerts)
            logs.append(LogManager.ALERTS, Log.line(ts(now), "WATCH", "MED", p.getName(), "opened " + key(l), now));
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onInvClose(InventoryCloseEvent e) {
        if (!(e.getPlayer() instanceof Player p)) return;
        stashClose(p, e.getInventory());
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onBlockExplode(BlockExplodeEvent e) { explosion(e.blockList(), "block"); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onEntityExplode(EntityExplodeEvent e) { explosion(e.blockList(), e.getEntity().getType().name().toLowerCase(Locale.ROOT)); }
    private void explosion(List<Block> blocks, String cause) {
        if (!cfg.currency.enabled) return;
        Map<Material, Integer> lost = new EnumMap<>(Material.class);
        int n = 0;
        for (Block b : blocks) { if (n++ > 4096) break; if (isCur(b.getType())) lost.merge(b.getType(), 1, Integer::sum); }
        for (var en : lost.entrySet())
            cur((UUID) null, "world", null, en.getKey(), en.getValue(), false, "EXPLOSION", blocks.isEmpty() ? null : blocks.get(0).getLocation(), cause);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onVehicleMove(VehicleMoveEvent e) {
        if (!cfg.logVehicleSpeed || !(e.getVehicle().getPassengers().stream().anyMatch(x -> x instanceof Player))) return;
        Player p = (Player) e.getVehicle().getPassengers().get(0);
        double d = e.getFrom().distance(e.getTo());
        Heat h = heatOf(p);
        long now = System.currentTimeMillis();
        if (now - h.lastVehicle < throttle(1000)) return;
        h.lastVehicle = now;
        double speed = d * 20;
        if (speed > cfg.vehicleSpeedThreshold)
            flag(p, null, "MOVEMENT", "VEHICLE_SPEED", "MED", String.format("%s %.1f b/s %s", low(e.getVehicle().getType()), speed, Log.at(e.getTo())), Instant.now(), LogManager.MOVEMENT);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onBreak(BlockBreakEvent e) {
        eventsSeen.incrementAndGet();
        Player p = e.getPlayer();
        Material m = e.getBlock().getType();
        Location l = e.getBlock().getLocation();
        SessionRecord r = sessionOf(p); r.blocksBroken++; r.breaks.merge(m, 1, Integer::sum);
        if (cfg.logEvents && interestingBlocks.contains(m))
            liveOf(p).appendEvent(Log.line(ts(Instant.now()), m == Material.ANCIENT_DEBRIS ? "NETHERITE" : "BREAK", "INFO", p.getName(), low(m) + " " + Log.at(l), Instant.now()));
        if (cfg.detectXray) {
            Detect d = detectOf(p);
            Instant now = Instant.now();
            boolean ore = oreMaterials.contains(m), stone = stoneMaterials.contains(m);
            d.pushBreak(now.toEpochMilli(), ore, stone, m, l.getBlockX(), l.getBlockY(), l.getBlockZ(), cfg.xrayWindowSeconds);
            if (ore) {
                logs.append(LogManager.XRAY, Log.line(ts(now), "XRAY", "INFO", p.getName(),
                        "ORE " + low(m) + " " + Log.at(l) + " â”‚ window ores=" + d.oreCount() + " stone=" + d.stoneCount(), now));
                d.chain(now.toEpochMilli(), l.getBlockX(), l.getBlockY(), l.getBlockZ(), cfg.xrayChainSeconds, cfg.xrayChainDistance);
                if (d.chainLen >= 4)
                    flag(p, null, "XRAY", "VEIN_CHAIN", "HIGH", String.format("%d consecutive ore hits â‰¤%ds/%db last=%s %s",
                            d.chainLen, cfg.xrayChainSeconds, cfg.xrayChainDistance, low(m), Log.at(l)), now, LogManager.XRAY);
            }
            int ores = d.oreCount(), st = d.stoneCount(), tot = ores + st;
            if (ores >= cfg.xrayMinOres && tot > 0) {
                double ratio = (double) ores / tot;
                if (ratio >= cfg.xrayOreRatio && st <= Math.max(cfg.xrayMinStone, ores)) {
                    StringBuilder sb = new StringBuilder();
                    d.oreTally().forEach((k, v) -> sb.append(low(k)).append('x').append(v).append(' '));
                    flag(p, null, "XRAY", "ORE_RATIO", "HIGH", String.format("ratio=%.3f ores=%d stone=%d window=%ds {%s} last=%s",
                            ratio, ores, st, cfg.xrayWindowSeconds, sb.toString().trim(), Log.at(l)), now, LogManager.XRAY);
                }
            }
        }
        if (cfg.detectFarms) detectOf(p).pushAction(System.currentTimeMillis(), l.getX(), l.getY(), l.getZ());
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onDamageByEntity(EntityDamageByEntityEvent e) {
        Instant now = Instant.now();
        if (e.getEntity() instanceof Player victim) {
            Detect vd = detectOf(victim);
            vd.lastHurtAt = now.toEpochMilli(); vd.fall = 0;
            Location vl = victim.getLocation();
            vd.kbX = vl.getX(); vd.kbZ = vl.getZ(); vd.kbCheckAt = now.toEpochMilli() + 400;
            if (e.getDamager() instanceof Player att) {
                vd.lastCombatAt = now.toEpochMilli(); vd.lastCombatWith = att.getName();
                detectOf(att).lastCombatAt = now.toEpochMilli(); detectOf(att).lastCombatWith = victim.getName();
                link(att, victim);
            }
            sessionOf(victim).damageTaken += e.getFinalDamage();
        }
        if (!(e.getDamager() instanceof Player p)) return;
        sessionOf(p).damageDealt += e.getFinalDamage();
        Detect d = detectOf(p);
        d.pushHit(now.toEpochMilli(), e.getEntity().getUniqueId(), cfg.reachWindowSeconds);
        if (!cfg.detectReach) return;
        Location a = p.getEyeLocation(), t = e.getEntity().getLocation().clone().add(0, e.getEntity().getHeight() * .5, 0);
        double dist = a.distance(t);
        double max = p.getGameMode() == GameMode.CREATIVE ? cfg.reachCreativeMaxDistance : cfg.reachMaxDistance;
        if (dist > max) flag(p, null, "COMBAT", "REACH", "HIGH", String.format("distance=%.2f max=%.2f target=%s %s", dist, max, low(e.getEntity().getType()), Log.at(p.getLocation())), now, LogManager.COMBAT);
        Vector to = t.toVector().subtract(a.toVector()), look = a.getDirection();
        if (to.lengthSquared() > 1e-4 && look.lengthSquared() > 1e-4) {
            double ang = Math.toDegrees(Math.acos(Math.max(-1, Math.min(1, look.normalize().dot(to.normalize())))));
            if (ang > cfg.reachMaxAngle) flag(p, null, "COMBAT", "INVALID_ANGLE", "HIGH", String.format("angle=%.1fÂ° target=%s %s", ang, low(e.getEntity().getType()), Log.at(p.getLocation())), now, LogManager.COMBAT);
            d.pushAngle(ang);
            if (d.angleSnapCount() >= 3) { flag(p, null, "COMBAT", "AIM_SNAP", "MED", d.angleSnapCount() + " large corrections " + Log.at(p.getLocation()), now, LogManager.COMBAT); d.clearAngles(); }
        }
        if (cfg.detectNoLineOfSight && !p.hasLineOfSight(e.getEntity()))
            flag(p, null, "COMBAT", "NO_LINE_OF_SIGHT", "HIGH", "through obstruction " + low(e.getEntity().getType()) + " " + Log.at(p.getLocation()), now, LogManager.COMBAT);
        if (d.hitsPerSecond() > cfg.reachHitsPerSecond) flag(p, null, "COMBAT", "HIT_RATE", "HIGH", d.hitsPerSecond() + " hits/s " + Log.at(p.getLocation()), now, LogManager.COMBAT);
        if (d.distinctTargets() >= cfg.reachMultiTargets) flag(p, null, "COMBAT", "MULTI_TARGET", "HIGH", d.distinctTargets() + " targets/" + cfg.reachWindowSeconds + "s " + Log.at(p.getLocation()), now, LogManager.COMBAT);
        if (d.swingWindow >= cfg.reachMinSwings && d.hitCount() > 0) {
            double ratio = (double) d.hitCount() / Math.max(1, d.swingWindow);
            if (ratio >= cfg.reachHitRatio) flag(p, null, "COMBAT", "HIT_RATIO", "MED", String.format("hits=%d swings=%d ratio=%.2f %s", d.hitCount(), d.swingWindow, ratio, Log.at(p.getLocation())), now, LogManager.COMBAT);
        }
        d.swingWindow = 0;
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onDamage(EntityDamageEvent e) { if (e.getEntity() instanceof Player p) { detectOf(p).lastHurtAt = System.currentTimeMillis(); detectOf(p).fall = 0; sessionOf(p).damageTaken += e.getFinalDamage(); } }
    @EventHandler(priority = EventPriority.MONITOR) public void onQuitCombat(PlayerQuitEvent e) { combatExit(e.getPlayer(), "DISCONNECT"); }
    @EventHandler(priority = EventPriority.MONITOR) public void onKickCombat(PlayerKickEvent e) { combatExit(e.getPlayer(), "KICK"); }
    private void combatExit(Player p, String how) {
        if (!cfg.detectCombatLog) return;
        Detect d = detectOf(p);
        if (d.lastCombatAt == 0) return;
        long dt = System.currentTimeMillis() - d.lastCombatAt;
        if (dt <= cfg.combatTagSeconds * 1000L) {
            flag(p, null, "COMBAT", "COMBAT_LOG", "HIGH", String.format("%s %.1fs after combat with %s %s", how, dt / 1000.0, d.lastCombatWith, Log.at(p.getLocation())), Instant.now(), LogManager.COMBAT);
            sessionOf(p).combatLogs++;
        }
    }
    private void combatEscape(Player p, String what) {
        if (!cfg.detectCombatLog) return;
        Detect d = detectOf(p);
        if (d.lastCombatAt == 0) return;
        long dt = System.currentTimeMillis() - d.lastCombatAt;
        if (dt <= cfg.combatTagSeconds * 1000L)
            flag(p, null, "COMBAT", "COMBAT_ESCAPE", "HIGH", String.format("%s %.1fs after combat %s", what, dt / 1000.0, Log.at(p.getLocation())), Instant.now(), LogManager.COMBAT);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onSetSpawn(PlayerSetSpawnEvent e) {
        Player p = e.getPlayer(); Location l = e.getLocation(); Instant now = Instant.now();
        SessionRecord r = sessionOf(p);
        String cause = String.valueOf(e.getCause());
        if (l == null || l.getWorld() == null) {
            r.spawnPos = "world_default"; r.spawnDim = "world_default";
            if (cfg.logSpawnpoints) logs.append(LogManager.SPAWNPOINTS, Log.line(ts(now), "SPAWN", "INFO", p.getName(), "CLEARED (" + cause + ")", now));
        } else {
            r.spawnPos = l.getBlockX() + "," + l.getBlockY() + "," + l.getBlockZ(); r.spawnDim = l.getWorld().getName();
            r.spawns.addLast(new SpawnRec(r.spawnPos, r.spawnDim, cause, now));
            while (r.spawns.size() > Math.max(4, cfg.spawnHistoryCap)) r.spawns.removeFirst();
            if (cfg.logSpawnpoints) logs.append(LogManager.SPAWNPOINTS, Log.line(ts(now), "SPAWN", "INFO", p.getName(),
                    "SET " + r.spawnPos + " dim=" + r.spawnDim + " cause=" + cause + " forced=" + e.isForced(), now));
        }
        sessionsDirty.set(true);
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onBedEnter(PlayerBedEnterEvent e) {
        if (e.getBedEnterResult() != PlayerBedEnterEvent.BedEnterResult.OK) return;
        Player p = e.getPlayer(); Location l = e.getBed().getLocation(); Instant now = Instant.now();
        SessionRecord r = sessionOf(p);
        r.bedPos = l.getBlockX() + "," + l.getBlockY() + "," + l.getBlockZ(); r.bedDim = l.getWorld().getName();
        r.beds.merge(r.bedDim + "|" + r.bedPos, 1, Integer::sum);
        sessionsDirty.set(true);
        if (cfg.logSpawnpoints) logs.append(LogManager.SPAWNPOINTS, Log.line(ts(now), "BED", "INFO", p.getName(), "SLEEP " + r.bedPos + " dim=" + r.bedDim, now));
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onRespawn(PlayerRespawnEvent e) {
        Location l = e.getRespawnLocation(); Instant now = Instant.now();
        if (cfg.logSpawnpoints) logs.append(LogManager.SPAWNPOINTS, Log.line(ts(now), "SPAWN", "INFO", e.getPlayer().getName(),
                "RESPAWN " + Log.coord(l) + " anchor=" + e.isAnchorSpawn() + " bed=" + e.isBedSpawn(), now));
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onJoin(PlayerJoinEvent e) {
        Player p = e.getPlayer(); String ip = ipOf(p); Instant now = Instant.now();
        Location l = p.getLocation(); String dim = l.getWorld().getName();
        SessionRecord r = sessionOf(p);
        r.name = p.getName(); r.joinTime = now; r.lastSeen = now;
        if (r.firstJoin == null) r.firstJoin = now;
        r.joinCount++;
        String prevIp = r.lastIp; r.lastIp = ip; r.knownIps.add(ip);
        r.ipHistory.addLast(new IpRecord(ip, now));
        while (r.ipHistory.size() > Math.max(4, cfg.ipHistoryCap)) r.ipHistory.removeFirst();
        ipIndex.computeIfAbsent(ip, k -> ConcurrentHashMap.newKeySet()).add(p.getUniqueId());
        r.lastLoginPos = l.clone(); r.lastLoginDim = dim; r.lastLoginAt = now;
        Location sp = p.getRespawnLocation();
        r.spawnPos = sp == null || sp.getWorld() == null ? "world_default" : sp.getBlockX() + "," + sp.getBlockY() + "," + sp.getBlockZ();
        r.spawnDim = sp == null || sp.getWorld() == null ? "world_default" : sp.getWorld().getName();
        sessionsDirty.set(true);
        String shared = "";
        if (cfg.sharedIpFlag) {
            long n = Bukkit.getOnlinePlayers().stream().filter(o -> !o.getUniqueId().equals(p.getUniqueId()) && ip.equals(ipOf(o))).count();
            if (n > 0) { shared = " [SHARED-IP count=" + (n + 1) + "]"; r.anomalyCounts.merge("SHARED_IP", 1, Integer::sum); }
        }
        String flag = prevIp != null && !prevIp.equals(ip) ? " [IP-CHANGE old=" + prevIp + "]" : "";
        if (!flag.isEmpty()) r.anomalyCounts.merge("IP_CHANGE", 1, Integer::sum);
        if (r.knownIps.size() > 1) r.anomalyCounts.merge("MULTI_IP", 1, Integer::sum);
        if (cfg.logIps) logs.append(LogManager.IPS, Log.line(ts(now), "JOIN", "INFO", r.name, "(" + p.getUniqueId() + ") -> " + ip + flag + shared, now));
        if (cfg.logActivity) logs.append(LogManager.ACTIVITY, Log.line(ts(now), "JOIN", "INFO", r.name, "from " + ip + " " + Log.at(l), now));
        if (cfg.logLoginLocs) logs.append(LogManager.LOGIN, Log.line(ts(now), "LOGIN", "INFO", r.name, Log.at(l) + " ip=" + ip, now));
        if (cfg.logSpawnpoints) logs.append(LogManager.SPAWNPOINTS, Log.line(ts(now), "SPAWN", "INFO", r.name, "CURRENT " + r.spawnPos + " dim=" + r.spawnDim, now));
        LiveState ls = liveOf(p);
        ls.appendEvent(Log.line(ts(now), "JOIN", "INFO", p.getName(), "ip=" + ip + " " + Log.at(l), now));
        indexDirty.set(true);
        conserve(p, now);
        if (cfg.detectAlts) submitIo(() -> altScan(p.getUniqueId(), p.getName(), ip, now));
        flushPlayerAsync(ls);
    }
    private void altScan(UUID id, String name, String ip, Instant now) {
        SessionRecord me = sessions.get(id); if (me == null) return;
        List<String> ev = new ArrayList<>(); int score = 0;
        for (UUID other : ipIndex.getOrDefault(ip, Set.of())) {
            if (other.equals(id)) continue;
            SessionRecord o = sessions.get(other); if (o == null) continue;
            score += 45; ev.add("SHARED_IP " + ip + " with " + o.name + " (+45)");
            if (o.lastSeen != null && me.firstJoin != null && Math.abs(Duration.between(o.lastSeen, me.firstJoin).toSeconds()) <= cfg.altJoinProximitySeconds) {
                score += 20; ev.add("JOIN_PROXIMITY " + o.name + " (+20)");
            }
        }
        for (SessionRecord o : sessions.values()) {
            if (o.uuid.equals(id)) continue;
            if (me.spawnPos != null && !me.spawnPos.equals("world_default") && me.spawnPos.equals(o.spawnPos) && Objects.equals(me.spawnDim, o.spawnDim)) {
                score += 25; ev.add("IDENTICAL_SPAWN " + me.spawnPos + " with " + o.name + " (+25)");
            }
            if (me.bedPos != null && me.bedPos.equals(o.bedPos) && Objects.equals(me.bedDim, o.bedDim)) {
                score += 30; ev.add("IDENTICAL_BED " + me.bedPos + " with " + o.name + " (+30)");
            }
            double sim = similarity(name, o.name == null ? "" : o.name);
            if (sim >= cfg.altNameSimilarity) { score += 15; ev.add(String.format("NAME_SIMILARITY %.2f with %s (+15)", sim, o.name)); }
            if (me.wealthGold > 0 && o.wealthGold > 0 && Math.abs(me.wealthGold - o.wealthGold) < 1.0) { score += 8; ev.add("IDENTICAL_WEALTH with " + o.name + " (+8)"); }
        }
        if (score <= 0 || ev.isEmpty()) return;
        int conf = Math.min(100, score);
        me.altConfidence = Math.max(me.altConfidence, conf); me.altEvidence = ev;
        sessionsDirty.set(true);
        String detail = "confidence=" + conf + "% â”‚ " + String.join(" ; ", ev);
        logs.append(LogManager.ALTS, Log.line(ts(now), "ALT", conf >= cfg.altConfidenceAlert ? "HIGH" : "MED", name, detail, now));
        logs.append(LogManager.DETECTIONS, Log.line(ts(now), "ALT", conf >= cfg.altConfidenceAlert ? "HIGH" : "MED", name, detail, now));
    }
    private static double similarity(String a, String b) {
        a = a.toLowerCase(Locale.ROOT); b = b.toLowerCase(Locale.ROOT);
        if (a.isEmpty() || b.isEmpty()) return 0;
        int[] prev = new int[b.length() + 1], cur = new int[b.length() + 1];
        for (int j = 0; j <= b.length(); j++) prev[j] = j;
        for (int i = 1; i <= a.length(); i++) {
            cur[0] = i;
            for (int j = 1; j <= b.length(); j++)
                cur[j] = Math.min(Math.min(cur[j - 1] + 1, prev[j] + 1), prev[j - 1] + (a.charAt(i - 1) == b.charAt(j - 1) ? 0 : 1));
            int[] t = prev; prev = cur; cur = t;
        }
        return 1.0 - (double) prev[b.length()] / Math.max(a.length(), b.length());
    }
    @EventHandler(priority = EventPriority.MONITOR)
    public void onQuit(PlayerQuitEvent e) {
        Player p = e.getPlayer(); Instant now = Instant.now();
        Location l = p.getLocation();
        SessionRecord r = sessions.get(p.getUniqueId());
        if (r == null) return;
        r.lastSeen = now; r.lastLeave = now; r.lastLogoutPos = l.clone(); r.lastLogoutDim = l.getWorld().getName(); r.lastLogoutAt = now;
        long ms = r.joinTime == null ? 0 : Duration.between(r.joinTime, now).toMillis();
        r.totalPlayMillis += ms; r.joinTime = null;
        sessionsDirty.set(true);
        conserve(p, now);
        Detect d = detectOf(p);
        if (cfg.dupe.enabled && d.lastContainerAt > 0 && System.currentTimeMillis() - d.lastContainerAt <= cfg.dupe.exitWindowMs)
            flag(p, null, "DUPE", "EXIT_AFTER_CONTAINER", "HIGH",
                    String.format("quit %dms after container interaction %s", System.currentTimeMillis() - d.lastContainerAt, Log.at(l)), now, LogManager.DUPING);
        if (cfg.logActivity) logs.append(LogManager.ACTIVITY, Log.line(ts(now), "QUIT", "INFO", r.name,
                Log.at(l) + " session=" + fmtDur(Duration.ofMillis(ms)) + " wealth=" + g(r.wealthGold), now));
        if (cfg.logSessions) logs.append(LogManager.SESSIONS, Log.line(ts(now), "SESSION", "INFO", r.name,
                "joins=" + r.joinCount + " total=" + fmtDur(Duration.ofMillis(r.totalPlayMillis)) + " wealth=" + g(r.wealthGold) + " detections=" + r.detections, now));
        if (cfg.logLogoutLocs) logs.append(LogManager.LOGOUT, Log.line(ts(now), "LOGOUT", "INFO", r.name, Log.at(l), now));
        LiveState ls = live.get(p.getUniqueId());
        if (ls != null) { ls.appendEvent(Log.line(ts(now), "LEAVE", "INFO", p.getName(), Log.at(l), now)); flushPlayerAsync(ls); }
        logs.closeLive(p.getUniqueId().toString());
        prevCounts.remove(p.getUniqueId()); heat.remove(p.getUniqueId());
        openSnapshot.remove(p.getUniqueId()); openKey.remove(p.getUniqueId());
        winIn.remove(p.getUniqueId()); winOut.remove(p.getUniqueId());
        indexDirty.set(true);
    }
    private void bootstrap(Player p) {
        SessionRecord r = sessionOf(p);
        if (r.joinTime == null) r.joinTime = Instant.now();
        conserve(p, Instant.now());
        indexDirty.set(true);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onPlace(BlockPlaceEvent e) {
        sessionOf(e.getPlayer()).blocksPlaced++;
        if (isCur(e.getBlock().getType())) cur(e.getPlayer(), null, e.getBlock().getType(), 1, false, "PLACE_BLOCK", e.getBlock().getLocation(), null);
        if (cfg.logEvents && interestingBlocks.contains(e.getBlock().getType()))
            liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "PLACE", "INFO", e.getPlayer().getName(), low(e.getBlock().getType()) + " " + Log.at(e.getBlock().getLocation()), Instant.now()));
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onTeleport(PlayerTeleportEvent e) { Location t = e.getTo(); if (t == null || t.getWorld() == null) return; combatEscape(e.getPlayer(), "TELEPORT " + e.getCause()); if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "TELEPORT", "INFO", e.getPlayer().getName(), e.getCause() + " -> " + Log.at(t), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onWorld(PlayerChangedWorldEvent e) { Instant n = Instant.now(); String m = e.getFrom().getName() + " -> " + e.getPlayer().getWorld().getName(); if (cfg.logActivity) logs.append(LogManager.ACTIVITY, Log.line(ts(n), "DIM", "INFO", e.getPlayer().getName(), m, n)); liveOf(e.getPlayer()).appendEvent(Log.line(ts(n), "DIM", "INFO", e.getPlayer().getName(), m, n)); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onXp(PlayerPickupExperienceEvent e) { int xp = e.getExperienceOrb().getExperience(); sessionOf(e.getPlayer()).xpGained += xp; if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "XP", "INFO", e.getPlayer().getName(), "+" + xp, Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onConsume(PlayerItemConsumeEvent e) { Player p = e.getPlayer(); if (isCur(e.getItem().getType())) cur(p, null, e.getItem().getType(), 1, false, "CONSUME", p.getLocation(), null); if (cfg.logEvents) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "ATE", "INFO", p.getName(), low(e.getItem().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onEnchant(EnchantItemEvent e) { if (!cfg.logEvents) return; StringBuilder sb = new StringBuilder(); e.getEnchantsToAdd().forEach((en, lv) -> sb.append(en.getKey().getKey()).append(':').append(lv).append(' ')); if (isCur(Material.LAPIS_LAZULI)) cur(e.getEnchanter(), null, Material.LAPIS_LAZULI, 1, false, "ENCHANT_COST", e.getEnchantBlock().getLocation(), null); liveOf(e.getEnchanter()).appendEvent(Log.line(ts(Instant.now()), "ENCHANT", "INFO", e.getEnchanter().getName(), low(e.getItem().getType()) + " {" + sb.toString().trim() + "}", Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onFish(PlayerFishEvent e) { if (cfg.detectFarms) { Location l = e.getPlayer().getLocation(); detectOf(e.getPlayer()).pushAction(System.currentTimeMillis(), l.getX(), l.getY(), l.getZ()); } if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "FISH", "INFO", e.getPlayer().getName(), low(e.getState().name()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onAnimation(PlayerAnimationEvent e) { if (cfg.logCps) heatOf(e.getPlayer()).swings++; }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onInteract(PlayerInteractEvent e) {
        if (!cfg.logInteract || e.getAction() == Action.PHYSICAL) return;
        Player p = e.getPlayer(); Heat h = heatOf(p);
        long now = System.currentTimeMillis();
        if (now - h.lastInteract < throttle(cfg.interactThrottleMs)) return;
        h.lastInteract = now;
        if (cfg.detectFarms) { Location l = p.getLocation(); detectOf(p).pushAction(now, l.getX(), l.getY(), l.getZ()); }
        Block b = e.getClickedBlock();
        liveOf(p).appendEvent(Log.line(ts(Instant.now()), "INTERACT", "INFO", p.getName(),
                e.getAction() + " item=" + (e.getItem() == null ? "-" : low(e.getItem().getType())) + " block=" + (b == null ? "-" : low(b.getType()) + " " + Log.coord(b.getLocation())), Instant.now()));
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onDeath(PlayerDeathEvent e) {
        Player p = e.getEntity(); Instant now = Instant.now(); Location l = p.getLocation();
        Player killer = p.getKiller();
        String cause = p.getLastDamageCause() != null ? low(p.getLastDamageCause().getCause().name()) : "unknown";
        SessionRecord r = sessionOf(p);
        r.deaths++; r.killstreak = 0; r.lastDeathPos = l.clone(); r.lastDeathDim = l.getWorld().getName(); r.lastDeathAt = now; r.lastDeathCause = cause;
        sessionsDirty.set(true);
        String line = Log.line(ts(now), "DEATH", "MED", r.name, Log.at(l) + " cause=" + cause + " attacker=" + (killer == null ? "-" : killer.getName()) + " wealth=" + g(r.wealthGold), now);
        if (cfg.logDeaths) logs.append(LogManager.DEATHS, line);
        if (cfg.logDeathLocs) logs.append(LogManager.DEATHLOCS, line);
        LiveState ls = liveOf(p); ls.appendEvent(line);
        for (ItemStack d : e.getDrops()) {
            if (d == null || !isCur(d.getType())) continue;
            cur(p, killer, d.getType(), d.getAmount(), false, "DEATH_DROP", l, killer == null ? "lost" : "to " + killer.getName());
            ledgerAdd(p, d.getType(), d.getAmount(), false, l);
            if (killer != null) { cur(killer, p, d.getType(), d.getAmount(), true, "DEATH_TAKE", l, "from " + p.getName()); link(p, killer); }
        }
        if (killer != null) { SessionRecord kr = sessionOf(killer); kr.kills++; kr.killstreak++; kr.bestStreak = Math.max(kr.bestStreak, kr.killstreak); }
        flushPlayerAsync(ls);
    }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onGameMode(PlayerGameModeChangeEvent e) { if (!cfg.logGameMode) return; Player p = e.getPlayer(); SessionRecord r = sessionOf(p); r.gamemodeChanges++; r.anomalyCounts.merge("GAMEMODE", 1, Integer::sum); liveOf(p).appendEvent(Log.line(ts(Instant.now()), "GAMEMODE", "MED", p.getName(), "-> " + e.getNewGameMode(), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onLevel(PlayerLevelChangeEvent e) { if (!cfg.logLevel) return; Player p = e.getPlayer(); int o = e.getOldLevel(), n = e.getNewLevel(); if (n - o >= cfg.levelJumpAlertThreshold) { sessionOf(p).levelJumps++; sessionOf(p).anomalyCounts.merge("LEVEL_JUMP", 1, Integer::sum); } liveOf(p).appendEvent(Log.line(ts(Instant.now()), "LEVEL", "INFO", p.getName(), o + " -> " + n, Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onFlight(PlayerToggleFlightEvent e) { if (!cfg.logFlight) return; Player p = e.getPlayer(); sessionOf(p).flyToggles++; if (e.isFlying()) sessionOf(p).anomalyCounts.merge("FLIGHT", 1, Integer::sum); liveOf(p).appendEvent(Log.line(ts(Instant.now()), "FLIGHT", "MED", p.getName(), e.isFlying() ? "ON" : "OFF", Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onTnt(TNTPrimeEvent e) { if (!cfg.logGrief || !(e.getPrimingEntity() instanceof Player p)) return; sessionOf(p).tntPrimed++; sessionOf(p).anomalyCounts.merge("TNT", 1, Integer::sum); String m = e.getCause() + " " + Log.coord(e.getBlock().getLocation()); liveOf(p).appendEvent(Log.line(ts(Instant.now()), "TNT_PRIME", "HIGH", p.getName(), m, Instant.now())); logs.append(LogManager.ALERTS, Log.line(ts(Instant.now()), "GRIEF", "HIGH", p.getName(), "TNT " + m, Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onIgnite(BlockIgniteEvent e) { if (!cfg.logGrief || e.getPlayer() == null) return; sessionOf(e.getPlayer()).ignitions++; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "IGNITE", "MED", e.getPlayer().getName(), e.getCause() + " " + Log.coord(e.getBlock().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onHangingPlace(HangingPlaceEvent e) { if (!cfg.logGrief) return; sessionOf(e.getPlayer()).hangingPlaced++; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "HANGING_PLACE", "INFO", e.getPlayer().getName(), low(e.getEntity().getType()) + " " + Log.coord(e.getBlock().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onHangingBreak(HangingBreakByEntityEvent e) { if (!cfg.logGrief || !(e.getRemover() instanceof Player p)) return; sessionOf(p).hangingBroken++; liveOf(p).appendEvent(Log.line(ts(Instant.now()), "HANGING_BREAK", "MED", p.getName(), low(e.getEntity().getType()) + " " + Log.coord(e.getEntity().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onEntityPlace(EntityPlaceEvent e) { if (!cfg.logGrief || e.getPlayer() == null) return; Player p = e.getPlayer(); sessionOf(p).entitiesPlaced++; String t = low(e.getEntity().getType()); if (t.equals("end_crystal")) { sessionOf(p).crystalsPlaced++; sessionOf(p).anomalyCounts.merge("CRYSTAL", 1, Integer::sum); } liveOf(p).appendEvent(Log.line(ts(Instant.now()), "ENTITY_PLACE", "INFO", p.getName(), t + " " + Log.coord(e.getBlock().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onArmorStand(PlayerArmorStandManipulateEvent e) { Player p = e.getPlayer(); sessionOf(p).armorStandSwaps++; detectOf(p).lastContainerAt = System.currentTimeMillis(); if (isCur(e.getArmorStandItem().getType())) cur(p, null, e.getArmorStandItem().getType(), e.getArmorStandItem().getAmount(), true, "STAND_OUT", p.getLocation(), e.getSlot().name()); if (isCur(e.getPlayerItem().getType())) cur(p, null, e.getPlayerItem().getType(), e.getPlayerItem().getAmount(), false, "STAND_IN", p.getLocation(), e.getSlot().name()); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onRiptide(PlayerRiptideEvent e) { if (cfg.logMovementAbilities) { sessionOf(e.getPlayer()).riptides++; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "RIPTIDE", "INFO", e.getPlayer().getName(), String.format("v=%.2f", e.getVelocity().length()), Instant.now())); } }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onBoost(PlayerElytraBoostEvent e) { if (cfg.logMovementAbilities) { sessionOf(e.getPlayer()).elytraBoosts++; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "ELYTRA_BOOST", "INFO", e.getPlayer().getName(), low(e.getItemStack().getType()), Instant.now())); } }
    @EventHandler(priority = EventPriority.MONITOR) public void onProjHit(ProjectileHitEvent e) { if (cfg.logEvents && e.getEntity().getShooter() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "PROJECTILE_HIT", "INFO", p.getName(), low(e.getEntity().getType()) + " -> " + (e.getHitEntity() != null ? low(e.getHitEntity().getType()) : e.getHitBlock() != null ? low(e.getHitBlock().getType()) : "air"), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onSplash(PotionSplashEvent e) { if (cfg.logEvents && e.getPotion().getShooter() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "POTION_SPLASH", "INFO", p.getName(), "hit=" + e.getAffectedEntities().size(), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onChat(AsyncChatEvent e) { if (cfg.logChat) logs.append(LogManager.CHAT, Log.line(ts(Instant.now()), "CHAT", "INFO", e.getPlayer().getName(), PlainTextComponentSerializer.plainText().serialize(e.message()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onSign(SignChangeEvent e) { if (!cfg.logEvents) return; StringBuilder sb = new StringBuilder(); for (var c : e.lines()) sb.append(PlainTextComponentSerializer.plainText().serialize(c)).append(" | "); liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "SIGN", "INFO", e.getPlayer().getName(), Log.at(e.getBlock().getLocation()) + " text=" + sb.toString().trim(), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onBook(PlayerEditBookEvent e) { if (!cfg.logEvents) return; StringBuilder sb = new StringBuilder(); for (String pg : e.getNewBookMeta().getPages()) sb.append(pg).append(" â "); liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "BOOK", "INFO", e.getPlayer().getName(), "pages=" + e.getNewBookMeta().getPageCount() + " " + sb, Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onAdvancement(PlayerAdvancementDoneEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "ADVANCEMENT", "INFO", e.getPlayer().getName(), e.getAdvancement().getKey().getKey(), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onShear(PlayerShearEntityEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "SHEAR", "INFO", e.getPlayer().getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onTame(EntityTameEvent e) { if (cfg.logEvents && e.getOwner() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "TAME", "INFO", p.getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onBreed(EntityBreedEvent e) { if (cfg.logEvents && e.getBreeder() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "BREED", "INFO", p.getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onLeash(PlayerLeashEntityEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "LEASH", "INFO", e.getPlayer().getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onUnleash(PlayerUnleashEntityEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "UNLEASH", "INFO", e.getPlayer().getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onPortal(PlayerPortalEvent e) { Location t = e.getTo(); if (t != null && t.getWorld() != null && cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "PORTAL", "INFO", e.getPlayer().getName(), "-> " + Log.at(t), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onLaunch(ProjectileLaunchEvent e) { if (cfg.logEvents && e.getEntity().getShooter() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "PROJECTILE", "INFO", p.getName(), low(e.getEntity().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onBow(EntityShootBowEvent e) { if (cfg.logEvents && e.getEntity() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "SHOOT", "INFO", p.getName(), String.format("force=%.2f", e.getForce()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onVehEnter(VehicleEnterEvent e) { if (cfg.logEvents && e.getEntered() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "VEHICLE_ENTER", "INFO", p.getName(), low(e.getVehicle().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onVehExit(VehicleExitEvent e) { if (cfg.logEvents && e.getExited() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "VEHICLE_EXIT", "INFO", p.getName(), low(e.getVehicle().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onBucketFill(PlayerBucketFillEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "BUCKET_FILL", "INFO", e.getPlayer().getName(), low(e.getBucket()) + " " + Log.coord(e.getBlock().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onBucketEmpty(PlayerBucketEmptyEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "BUCKET_EMPTY", "INFO", e.getPlayer().getName(), low(e.getBucket()) + " " + Log.coord(e.getBlock().getLocation()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onItemBreak(PlayerItemBreakEvent e) { if (isCur(e.getBrokenItem().getType())) cur(e.getPlayer(), null, e.getBrokenItem().getType(), 1, false, "VOID", e.getPlayer().getLocation(), "item broke"); if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "ITEM_BREAK", "INFO", e.getPlayer().getName(), low(e.getBrokenItem().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onSwap(PlayerSwapHandItemsEvent e) { if (cfg.logEvents) liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "SWAP_HAND", "INFO", e.getPlayer().getName(), low(e.getMainHandItem().getType()) + " <-> " + low(e.getOffHandItem().getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true) public void onHeal(EntityRegainHealthEvent e) { if (cfg.logHeals && e.getEntity() instanceof Player p) liveOf(p).appendEvent(Log.line(ts(Instant.now()), "HEAL", "INFO", p.getName(), String.format("+%.1f %s", e.getAmount(), e.getRegainReason()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onSprint(PlayerToggleSprintEvent e) { if (!cfg.logSprintSneak) return; Heat h = heatOf(e.getPlayer()); long n = System.currentTimeMillis(); if (n - h.lastSprint < throttle(cfg.sprintThrottleMs)) return; h.lastSprint = n; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "SPRINT", "INFO", e.getPlayer().getName(), e.isSprinting() ? "ON" : "OFF", Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onSneak(PlayerToggleSneakEvent e) { if (!cfg.logSprintSneak) return; Heat h = heatOf(e.getPlayer()); long n = System.currentTimeMillis(); if (n - h.lastSneak < throttle(cfg.sprintThrottleMs)) return; h.lastSneak = n; liveOf(e.getPlayer()).appendEvent(Log.line(ts(Instant.now()), "SNEAK", "INFO", e.getPlayer().getName(), e.isSneaking() ? "ON" : "OFF", Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onHeld(PlayerItemHeldEvent e) { if (!cfg.logHeld) return; Player p = e.getPlayer(); ItemStack st = p.getInventory().getItem(e.getNewSlot()); if (st == null) return; String n = st.getType().name(); if (!isCur(st.getType()) && !n.endsWith("_SWORD") && !n.endsWith("_AXE") && !n.equals("BOW") && !n.equals("TRIDENT")) return; Heat h = heatOf(p); long now = System.currentTimeMillis(); if (now - h.lastHeld < throttle(cfg.heldThrottleMs)) return; h.lastHeld = now; liveOf(p).appendEvent(Log.line(ts(Instant.now()), "HELD", "INFO", p.getName(), "[" + e.getNewSlot() + "] " + low(st.getType()), Instant.now())); }
    @EventHandler(priority = EventPriority.MONITOR) public void onPreLogin(AsyncPlayerPreLoginEvent e) {
        if (!cfg.logPrelogin) return;
        String ip = e.getAddress() == null ? "?" : e.getAddress().getHostAddress();
        Instant now = Instant.now();
        if (cfg.logConnections) logs.append(LogManager.CONNECTIONS, Log.line(ts(now), "PRELOGIN", "INFO", e.getName(), "(" + e.getUniqueId() + ") ip=" + ip + " result=" + e.getLoginResult(), now));
        if (e.getLoginResult() != AsyncPlayerPreLoginEvent.Result.ALLOWED) {
            SessionRecord r = sessions.get(e.getUniqueId());
            if (r != null) { r.failedLogins++; r.anomalyCounts.merge("FAILED_LOGIN", 1, Integer::sum); sessionsDirty.set(true); }
            logs.append(LogManager.SECURITY, Log.line(ts(now), "SECURITY", "MED", e.getName(), "LOGIN_DENIED " + e.getLoginResult() + " ip=" + ip, now));
        }
    }
    @EventHandler(priority = EventPriority.MONITOR) public void onKick(PlayerKickEvent e) {
        Player p = e.getPlayer(); Instant now = Instant.now();
        SessionRecord r = sessionOf(p); r.kicks++; r.anomalyCounts.merge("KICK", 1, Integer::sum);
        String reason = PlainTextComponentSerializer.plainText().serialize(e.reason());
        if (cfg.logConnections) logs.append(LogManager.CONNECTIONS, Log.line(ts(now), "KICK", "MED", p.getName(), "cause=" + e.getCause() + " " + reason, now));
    }
    private void coordDump() {
        var players = Bukkit.getOnlinePlayers(); if (players.isEmpty()) return;
        Instant now = Instant.now();
        StringBuilder sb = new StringBuilder(Log.section("COORDINATE + WEALTH SNAPSHOT @ " + ts(now))).append('\n');
        sb.append(String.format("  %-16s %10s %9s %10s %-18s %12s %s%n", "SUBJECT", "X", "Y", "Z", "DIMENSION", "WEALTH", "FLAGS"));
        sb.append("  ").append("â”€".repeat(110)).append('\n');
        for (Player p : players) {
            try {
                Location l = p.getLocation(); World w = l.getWorld(); String dim = w.getName();
                SessionRecord r = sessionOf(p);
                List<String> flags = new ArrayList<>(4);
                boolean first = r.lastPos == null || r.lastDim == null;
                boolean same = !first && w.equals(r.lastPos.getWorld());
                if (!first && !r.lastDim.equals(dim)) flags.add("DIM=" + dim);
                if (same) {
                    double delta = l.distance(r.lastPos), speed = delta / effectiveCoordInterval;
                    if (delta < 0.5) { long idle = r.lastSignificantMove != null ? Duration.between(r.lastSignificantMove, now).toSeconds() : 0; flags.add(idle >= cfg.afkThresholdSeconds ? "AFK=" + shortDur(idle) : "IDLE"); }
                    else if (delta > cfg.coordTeleportThreshold) { flags.add(String.format("FAR=%.0f", delta)); r.anomalyCounts.merge("FAR", 1, Integer::sum); }
                    else { flags.add(String.format("MOVE=%.1f", delta)); r.distanceMoved += delta; }
                    if (speed > cfg.speedSuspicionBlocksPerSecond) { flags.add(String.format("SPEED=%.0f", speed)); r.anomalyCounts.merge("SPEED", 1, Integer::sum); }
                    if (delta > 1.0) r.lastSignificantMove = now;
                }
                if (l.getY() < w.getMinHeight() || l.getY() >= w.getMaxHeight()) { flags.add(String.format("OOB_Y=%.0f", l.getY())); r.anomalyCounts.merge("OOB_Y", 1, Integer::sum); }
                if (r.lastSignificantMove == null) r.lastSignificantMove = now;
                r.lastPos = l.clone(); r.lastDim = dim; r.lastSeen = now;
                conserve(p, now);
                sb.append(String.format("  %-16s %10.2f %9.2f %10.2f %-18s %12s %s%n", r.name, l.getX(), l.getY(), l.getZ(), dim, g(r.wealthGold), flags.isEmpty() ? "-" : String.join(" ", flags)));
                r.invHistory.addLast(new InvSnap(now, serializeInventory(p)));
                while (r.invHistory.size() > Math.max(1, cfg.inventoryHistoryDepth)) r.invHistory.removeFirst();
            } catch (Throwable t) { getLogger().warning("coord " + p.getName() + ": " + t.getMessage()); }
        }
        logs.append(LogManager.LOCATIONS, sb.toString());
        sessionsDirty.set(true);
    }
    private void pumpScans() {
        scanLock.lock();
        try {
            if (scans.isEmpty()) return;
            ScanJob j = scans.peekFirst();
            int budget = degraded ? 1 : Math.max(1, cfg.scanChunksPerTick);
            while (budget-- > 0 && j.idx < j.chunks.size()) {
                int[] c = j.chunks.get(j.idx++);
                if (!j.world.isChunkLoaded(c[0], c[1])) continue;
                j.snaps.add(new Snap(c[0], c[1], j.world.getChunkAt(c[0], c[1]).getChunkSnapshot()));
            }
            if (j.idx >= j.chunks.size()) { scans.removeFirst(); final ScanJob done = j; submitScan(() -> analyzeScan(done)); }
        } finally { scanLock.unlock(); }
    }
    private void startScan(CommandSender s, World w, int cx, int cz, int radius, boolean veins) {
        int r = Math.max(1, Math.min(cfg.scanMaxRadius, radius));
        int c0x = (cx - r) >> 4, c1x = (cx + r) >> 4, c0z = (cz - r) >> 4, c1z = (cz + r) >> 4;
        List<int[]> chunks = new ArrayList<>();
        for (int x = c0x; x <= c1x; x++) for (int z = c0z; z <= c1z; z++) if (w.isChunkLoaded(x, z)) chunks.add(new int[]{x, z});
        if (chunks.isEmpty()) { err(s, "no loaded chunks in radius " + r); return; }
        scanLock.lock(); try { scans.addLast(new ScanJob(s, w, chunks, veins, cx, cz, r)); } finally { scanLock.unlock(); }
        send(s, String.format("scan queued: %s â”‚ dim=%s center=%d,%d radius=%d â”‚ %d chunks â”‚ budget=%d/tick",
                veins ? "ORE VEINS" : "INFRASTRUCTURE", w.getName(), cx, cz, r, chunks.size(), degraded ? 1 : cfg.scanChunksPerTick));
        logs.append(veins ? LogManager.VEINS : LogManager.INFRA, Log.line(ts(Instant.now()), "SCAN", "INFO", s.getName(),
                "QUEUED " + (veins ? "veins" : "infra") + " dim=" + w.getName() + " center=" + cx + "," + cz + " r=" + r + " chunks=" + chunks.size(), Instant.now()));
    }
    private void analyzeScan(ScanJob j) {
        try {
            int yMin = j.world.getMinHeight(), yMax = j.world.getMaxHeight();
            Instant now = Instant.now();
            StringBuilder sb = new StringBuilder();
            if (j.veins) {
                Map<Vec3, Material> ores = new HashMap<>();
                for (Snap sn : j.snaps) {
                    int bx = sn.cx << 4, bz = sn.cz << 4;
                    for (int y = yMin; y < yMax && ores.size() < cfg.scanMaxOreCells; y++)
                        for (int x = 0; x < 16; x++) for (int z = 0; z < 16; z++) {
                            Material m = sn.snap.getBlockType(x, y, z);
                            if (oreMaterials.contains(m)) ores.put(new Vec3(bx + x, y, bz + z), m);
                        }
                }
                List<Vein> veins = new ArrayList<>();
                Set<Vec3> seen = new HashSet<>();
                for (var en : ores.entrySet()) {
                    if (seen.contains(en.getKey())) continue;
                    Material mat = en.getValue();
                    Deque<Vec3> stack = new ArrayDeque<>(); List<Vec3> cells = new ArrayList<>();
                    stack.push(en.getKey()); seen.add(en.getKey());
                    while (!stack.isEmpty()) {
                        Vec3 v = stack.pop(); cells.add(v);
                        for (Vec3 n : v.neighbors()) { if (seen.contains(n)) continue; Material nm = ores.get(n); if (nm != mat) continue; seen.add(n); stack.push(n); }
                    }
                    if (cells.size() >= cfg.veinMinSize) veins.add(new Vein(mat, cells));
                }
                veins.sort(Comparator.comparingDouble((Vein v) -> val(v.mat, v.cells.size())).reversed());
                sb.append(Log.section("ORE VEIN SCAN Â· " + j.world.getName() + " Â· center " + j.cx + "," + j.cz + " Â· r=" + j.radius)).append('\n');
                sb.append(String.format("  %-26s %6s %14s %10s   %s%n", "MATERIAL", "SIZE", "CENTROID", "VALUE(g)", "BOUNDS"));
                sb.append("  ").append("â”€".repeat(112)).append('\n');
                int i = 0; double total = 0;
                for (Vein v : veins) { total += val(v.mat, v.cells.size()); if (i++ >= cfg.scanMaxResults) continue;
                    sb.append(String.format("  %-26s %6d %14s %10s   %s%n", low(v.mat), v.cells.size(), v.centroid(), g(val(v.mat, v.cells.size())), v.bounds())); }
                sb.append("  ").append("â”€".repeat(112)).append('\n');
                sb.append(String.format("  veins=%d  ore cells=%d  estimated value=%s  chunks=%d%n", veins.size(), ores.size(), g(total), j.snaps.size()));
                logs.append(LogManager.VEINS, sb.toString());
            } else {
                int cell = Math.max(8, cfg.infraCellSize);
                Map<String, Infra> map = new HashMap<>();
                for (Snap sn : j.snaps) {
                    int bx = sn.cx << 4, bz = sn.cz << 4;
                    for (int y = yMin; y < yMax; y++) for (int x = 0; x < 16; x++) for (int z = 0; z < 16; z++) {
                        Material m = sn.snap.getBlockType(x, y, z);
                        if (!infraMaterials.contains(m)) continue;
                        int wx = bx + x, wz = bz + z;
                        String k = Math.floorDiv(wx, cell) + "," + Math.floorDiv(wz, cell);
                        map.computeIfAbsent(k, kk -> new Infra(kk, Math.floorDiv(wx, cell) * cell + cell / 2, Math.floorDiv(wz, cell) * cell + cell / 2)).add(m, wx, y, wz);
                    }
                }
                List<Infra> list = new ArrayList<>(map.values());
                for (Infra inf : list) inf.classify(cfg.infraMinBlocks);
                list.removeIf(inf -> inf.total < cfg.infraMinBlocks);
                list.sort(Comparator.comparingInt((Infra inf) -> inf.total).reversed());
                sb.append(Log.section("INFRASTRUCTURE SCAN Â· " + j.world.getName() + " Â· center " + j.cx + "," + j.cz + " Â· r=" + j.radius)).append('\n');
                sb.append(String.format("  %-18s %8s %8s %6s   %-44s %s%n", "CLASS", "X", "Z", "BLOCKS", "COMPOSITION", "ANCHOR"));
                sb.append("  ").append("â”€".repeat(120)).append('\n');
                int i = 0;
                for (Infra inf : list) { if (i++ >= cfg.scanMaxResults) break; sb.append(String.format("  %-18s %8d %8d %6d   %-44s %s%n", inf.kind, inf.x, inf.z, inf.total, inf.composition(), inf.anchor)); }
                sb.append("  ").append("â”€".repeat(120)).append('\n').append("  sites=").append(list.size()).append("  chunks=").append(j.snaps.size()).append('\n');
                logs.append(LogManager.INFRA, sb.toString());
            }
            final String out = sb.toString();
            Bukkit.getScheduler().runTask(this, () -> send(j.sender, out));
        } catch (Throwable t) { getLogger().warning("scan analysis: " + t); }
    }
    private void flushInternal() {
        Path root = logs.liveDir(); if (root == null) return;
        for (LiveState ls : live.values()) flushOne(ls);
        if (indexDirty.compareAndSet(true, false)) writeIndex(root);
    }
    private void flushPlayerAsync(LiveState ls) { submitIo(() -> flushOne(ls)); }
    private void flushOne(LiveState ls) {
        String pos = ls.drainPos(), ev = ls.drainEvents();
        if (pos == null && ev == null && !ls.metaDirty) return;
        logs.liveAppend(ls.uuid.toString(), pos, ev);
        if (ls.metaDirty) { logs.liveMeta(ls.uuid.toString(), meta(ls)); ls.metaDirty = false; }
    }
    private String meta(LiveState ls) {
        JsonObject o = new JsonObject();
        o.addProperty("uuid", ls.uuid.toString()); o.addProperty("name", ls.name);
        o.addProperty("lastSeen", ls.lastSeen == null ? null : ls.lastSeen.toString());
        if (ls.lastPos != null) { o.addProperty("x", ls.lastPos.getX()); o.addProperty("y", ls.lastPos.getY()); o.addProperty("z", ls.lastPos.getZ()); }
        o.addProperty("dim", ls.lastDim); o.addProperty("samples", ls.sampleCount);
        SessionRecord r = sessions.get(ls.uuid);
        if (r != null) { o.addProperty("wealthGold", r.wealthGold); o.addProperty("detections", r.detections); }
        o.addProperty("writtenAt", Instant.now().toString());
        return GSON.toJson(o);
    }
    private void writeIndex(Path root) {
        try {
            Files.createDirectories(root);
            StringBuilder sb = new StringBuilder(Log.section("LIVE INDEX")).append('\n');
            sb.append(String.format("  %-16s %-36s %-18s %12s %8s%n", "SUBJECT", "UUID", "DIMENSION", "WEALTH", "SAMPLES"));
            sb.append("  ").append("â”€".repeat(100)).append('\n');
            for (LiveState ls : live.values()) {
                SessionRecord r = sessions.get(ls.uuid);
                sb.append(String.format("  %-16s %-36s %-18s %12s %8d%n", ls.name, ls.uuid, ls.lastDim == null ? "-" : ls.lastDim, r == null ? "-" : g(r.wealthGold), ls.sampleCount));
            }
            Files.writeString(root.resolve("_index.log"), sb.toString(), StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING);
        } catch (IOException e) { getLogger().warning("index: " + e.getMessage()); }
    }
    private Path statePath() { return logs.logDir().resolve("state.log"); }
    private void loadState() {
        if (!cfg.persistSessions) return;
        Path f = statePath(); if (!Files.exists(f)) return;
        try {
            JsonObject root = JsonParser.parseString(Files.readString(f)).getAsJsonObject();
            JsonObject data = root.has("data") ? root.getAsJsonObject("data") : root;
            for (var e : data.entrySet()) {
                try {
                    UUID id = UUID.fromString(e.getKey());
                    JsonObject o = e.getValue().getAsJsonObject();
                    SessionRecord r = new SessionRecord(id, get(o, "name"));
                    r.joinCount = i(o, "joinCount"); r.totalPlayMillis = l(o, "totalPlayMillis"); r.distanceMoved = d(o, "distanceMoved");
                    r.deaths = i(o, "deaths"); r.kills = i(o, "kills"); r.bestStreak = i(o, "bestStreak");
                    r.damageDealt = d(o, "damageDealt"); r.damageTaken = d(o, "damageTaken"); r.xpGained = l(o, "xpGained"); r.trades = i(o, "trades");
                    r.blocksBroken = l(o, "blocksBroken"); r.blocksPlaced = l(o, "blocksPlaced");
                    r.commandsExecuted = l(o, "commandsExecuted"); r.invalidCommands = i(o, "invalidCommands"); r.deniedCommands = i(o, "deniedCommands");
                    r.tabCompletes = l(o, "tabCompletes"); r.swings = l(o, "swings"); r.cpsPeak = i(o, "cpsPeak"); r.containerTransfers = l(o, "containerTransfers");
                    r.tntPrimed = i(o, "tntPrimed"); r.ignitions = i(o, "ignitions"); r.hangingBroken = i(o, "hangingBroken"); r.crystalsPlaced = i(o, "crystalsPlaced");
                    r.gamemodeChanges = i(o, "gamemodeChanges"); r.flyToggles = i(o, "flyToggles"); r.levelJumps = i(o, "levelJumps");
                    r.kicks = i(o, "kicks"); r.failedLogins = i(o, "failedLogins"); r.detections = i(o, "detections"); r.combatLogs = i(o, "combatLogs");
                    r.altConfidence = i(o, "altConfidence"); r.wealthGold = d(o, "wealthGold"); r.wealthPeak = d(o, "wealthPeak");
                    r.currencyInGold = d(o, "currencyInGold"); r.currencyOutGold = d(o, "currencyOutGold");
                    r.currencyInUnits = l(o, "currencyInUnits"); r.currencyOutUnits = l(o, "currencyOutUnits");
                    r.lastIp = get(o, "lastIp"); r.spawnPos = get(o, "spawnPos"); r.spawnDim = get(o, "spawnDim");
                    r.bedPos = get(o, "bedPos"); r.bedDim = get(o, "bedDim");
                    r.firstJoin = inst(o, "firstJoin"); r.lastSeen = inst(o, "lastSeen");
                    if (o.has("knownIps")) for (var ip : o.getAsJsonArray("knownIps")) r.knownIps.add(ip.getAsString());
                    if (o.has("ipHistory")) for (var el : o.getAsJsonArray("ipHistory")) { JsonObject io = el.getAsJsonObject(); r.ipHistory.addLast(new IpRecord(get(io, "ip"), inst(io, "at"))); }
                    if (o.has("spawns")) for (var el : o.getAsJsonArray("spawns")) { JsonObject so = el.getAsJsonObject(); r.spawns.addLast(new SpawnRec(get(so, "pos"), get(so, "dim"), get(so, "cause"), inst(so, "at"))); }
                    if (o.has("anomalyCounts")) for (var en : o.getAsJsonObject("anomalyCounts").entrySet()) r.anomalyCounts.put(en.getKey(), en.getValue().getAsInt());
                    if (o.has("channelCounts")) for (var en : o.getAsJsonObject("channelCounts").entrySet()) r.channelCounts.put(en.getKey(), en.getValue().getAsInt());
                    if (o.has("holdings")) for (var en : o.getAsJsonObject("holdings").entrySet()) { Material m = Material.matchMaterial(en.getKey()); if (m != null) holdings.computeIfAbsent(id, k -> new EnumMap<>(Material.class)).put(m, en.getValue().getAsInt()); }
                    for (String ip : r.knownIps) ipIndex.computeIfAbsent(ip, k -> ConcurrentHashMap.newKeySet()).add(id);
                    sessions.put(id, r);
                } catch (Throwable ignored) {}
            }
            if (root.has("supply")) for (var en : root.getAsJsonObject("supply").entrySet()) {
                Material m = Material.matchMaterial(en.getKey()); if (m == null) continue;
                JsonArray a = en.getValue().getAsJsonArray();
                supply.put(m, new long[]{a.get(0).getAsLong(), a.get(1).getAsLong()});
            }
            getLogger().info("restored " + sessions.size() + " dossiers, " + supply.size() + " supply counters");
        } catch (Throwable t) { getLogger().warning("state load: " + t); }
    }
    private void saveState() {
        if (!cfg.persistSessions) return;
        try {
            JsonObject data = new JsonObject();
            for (SessionRecord r : sessions.values()) {
                JsonObject o = new JsonObject();
                o.addProperty("name", r.name);
                o.addProperty("joinCount", r.joinCount); o.addProperty("totalPlayMillis", r.totalPlayMillis); o.addProperty("distanceMoved", r.distanceMoved);
                o.addProperty("deaths", r.deaths); o.addProperty("kills", r.kills); o.addProperty("bestStreak", r.bestStreak);
                o.addProperty("damageDealt", r.damageDealt); o.addProperty("damageTaken", r.damageTaken); o.addProperty("xpGained", r.xpGained); o.addProperty("trades", r.trades);
                o.addProperty("blocksBroken", r.blocksBroken); o.addProperty("blocksPlaced", r.blocksPlaced);
                o.addProperty("commandsExecuted", r.commandsExecuted); o.addProperty("invalidCommands", r.invalidCommands); o.addProperty("deniedCommands", r.deniedCommands);
                o.addProperty("tabCompletes", r.tabCompletes); o.addProperty("swings", r.swings); o.addProperty("cpsPeak", r.cpsPeak); o.addProperty("containerTransfers", r.containerTransfers);
                o.addProperty("tntPrimed", r.tntPrimed); o.addProperty("ignitions", r.ignitions); o.addProperty("hangingBroken", r.hangingBroken); o.addProperty("crystalsPlaced", r.crystalsPlaced);
                o.addProperty("gamemodeChanges", r.gamemodeChanges); o.addProperty("flyToggles", r.flyToggles); o.addProperty("levelJumps", r.levelJumps);
                o.addProperty("kicks", r.kicks); o.addProperty("failedLogins", r.failedLogins); o.addProperty("detections", r.detections); o.addProperty("combatLogs", r.combatLogs);
                o.addProperty("altConfidence", r.altConfidence); o.addProperty("wealthGold", r.wealthGold); o.addProperty("wealthPeak", r.wealthPeak);
                o.addProperty("currencyInGold", r.currencyInGold); o.addProperty("currencyOutGold", r.currencyOutGold);
                o.addProperty("currencyInUnits", r.currencyInUnits); o.addProperty("currencyOutUnits", r.currencyOutUnits);
                o.addProperty("lastIp", r.lastIp); o.addProperty("spawnPos", r.spawnPos); o.addProperty("spawnDim", r.spawnDim);
                o.addProperty("bedPos", r.bedPos); o.addProperty("bedDim", r.bedDim);
                o.addProperty("firstJoin", r.firstJoin == null ? null : r.firstJoin.toString());
                o.addProperty("lastSeen", r.lastSeen == null ? null : r.lastSeen.toString());
                JsonArray ips = new JsonArray(); r.knownIps.forEach(ips::add); o.add("knownIps", ips);
                JsonArray hist = new JsonArray();
                synchronized (r.ipHistory) { for (IpRecord ir : r.ipHistory) { JsonObject io = new JsonObject(); io.addProperty("ip", ir.ip()); io.addProperty("at", ir.at() == null ? null : ir.at().toString()); hist.add(io); } }
                o.add("ipHistory", hist);
                JsonArray sp = new JsonArray();
                synchronized (r.spawns) { for (SpawnRec sr : r.spawns) { JsonObject so = new JsonObject(); so.addProperty("pos", sr.pos()); so.addProperty("dim", sr.dim()); so.addProperty("cause", sr.cause()); so.addProperty("at", sr.at() == null ? null : sr.at().toString()); sp.add(so); } }
                o.add("spawns", sp);
                JsonObject an = new JsonObject(); r.anomalyCounts.forEach(an::addProperty); o.add("anomalyCounts", an);
                JsonObject ch = new JsonObject(); r.channelCounts.forEach(ch::addProperty); o.add("channelCounts", ch);
                JsonObject ho = new JsonObject();
                Map<Material, Integer> h = holdings.get(r.uuid);
                if (h != null) h.forEach((m, c) -> ho.addProperty(m.name(), c));
                o.add("holdings", ho);
                data.add(r.uuid.toString(), o);
            }
            JsonObject root = new JsonObject();
            root.addProperty("product", "PANOPTICON"); root.addProperty("vendor", VENDOR); root.addProperty("version", VERSION);
            JsonObject sup = new JsonObject();
            supply.forEach((m, v) -> { JsonArray a = new JsonArray(); a.add(v[0]); a.add(v[1]); sup.add(m.name(), a); });
            root.add("supply", sup);
            root.add("data", data);
            Path target = statePath(); Files.createDirectories(target.getParent());
            Path tmp = target.resolveSibling("state.log.tmp");
            Files.writeString(tmp, GSON.toJson(root), StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING);
            try { Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE); }
            catch (Throwable t) { Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING); }
            sessionsDirty.set(false);
        } catch (Throwable t) { getLogger().warning("state save: " + t); }
    }
    private void initSets() {
        interestingBlocks.clear(); oreMaterials.clear(); stoneMaterials.clear(); containerMaterials.clear(); infraMaterials.clear();
        for (Material m : Material.values()) {
            if (!m.isBlock()) continue;
            String n = m.name();
            if (n.endsWith("_LOG") || n.endsWith("_WOOD") || n.endsWith("_ORE") || m == Material.ANCIENT_DEBRIS
                    || m == Material.NETHERITE_BLOCK || m == Material.ENCHANTING_TABLE || m == Material.END_PORTAL_FRAME) interestingBlocks.add(m);
            if (n.endsWith("_ORE") || m == Material.ANCIENT_DEBRIS || m == Material.RAW_IRON_BLOCK
                    || m == Material.RAW_GOLD_BLOCK || m == Material.RAW_COPPER_BLOCK) oreMaterials.add(m);
        }
        addTag(Tag.LOGS); addTag(Tag.DIAMOND_ORES); addTag(Tag.IRON_ORES); addTag(Tag.GOLD_ORES);
        addTag(Tag.EMERALD_ORES); addTag(Tag.REDSTONE_ORES); addTag(Tag.LAPIS_ORES); addTag(Tag.COPPER_ORES); addTag(Tag.COAL_ORES);
        oreMaterials.addAll(Arrays.asList(Material.NETHER_QUARTZ_ORE, Material.NETHER_GOLD_ORE, Material.ANCIENT_DEBRIS));
        stoneMaterials.addAll(Arrays.asList(Material.STONE, Material.DEEPSLATE, Material.ANDESITE, Material.DIORITE, Material.GRANITE,
                Material.TUFF, Material.CALCITE, Material.DRIPSTONE_BLOCK, Material.NETHERRACK, Material.BASALT, Material.BLACKSTONE,
                Material.END_STONE, Material.SMOOTH_BASALT, Material.COBBLED_DEEPSLATE));
        containerMaterials.addAll(Arrays.asList(Material.CHEST, Material.TRAPPED_CHEST, Material.BARREL, Material.HOPPER, Material.DROPPER,
                Material.DISPENSER, Material.FURNACE, Material.BLAST_FURNACE, Material.SMOKER, Material.BREWING_STAND, Material.ENDER_CHEST,
                Material.CRAFTER, Material.DECORATED_POT, Material.CHISELED_BOOKSHELF, Material.LECTERN));
        try { containerMaterials.addAll(Tag.SHULKER_BOXES.getValues()); } catch (Throwable ignored) {}
        infraMaterials.addAll(containerMaterials);
        infraMaterials.addAll(Arrays.asList(Material.ENCHANTING_TABLE, Material.ANVIL, Material.BEACON, Material.SPAWNER,
                Material.NETHER_PORTAL, Material.END_PORTAL, Material.END_PORTAL_FRAME, Material.RESPAWN_ANCHOR, Material.RAIL,
                Material.POWERED_RAIL, Material.DETECTOR_RAIL, Material.ACTIVATOR_RAIL, Material.FARMLAND, Material.OBSERVER,
                Material.PISTON, Material.STICKY_PISTON, Material.SMITHING_TABLE, Material.GRINDSTONE, Material.STONECUTTER,
                Material.COMPOSTER, Material.CAULDRON, Material.CONDUIT, Material.LODESTONE, Material.OBSIDIAN));
        try { infraMaterials.addAll(Tag.BEDS.getValues()); } catch (Throwable ignored) {}
        oreStatic = oreMaterials;
        getLogger().info("sets: ores=" + oreMaterials.size() + " stone=" + stoneMaterials.size() + " infra=" + infraMaterials.size());
    }
    private void addTag(Tag<Material> t) { try { for (Material m : t.getValues()) if (m.isBlock()) interestingBlocks.add(m); } catch (Throwable e) { getLogger().warning("tag: " + e.getMessage()); } }
    private final class Cmd implements CommandExecutor, TabCompleter {
        @Override public boolean onCommand(CommandSender s, Command c, String label, String[] a) {
            String sub = a.length == 0 ? "help" : a[0].toLowerCase(Locale.ROOT);
            if (!authorize(s, a, sub)) return true;
            switch (sub) {
                case "help" -> help(s);
                case "status" -> status(s);
                case "debug" -> debug(s);
                case "perf" -> perf(s);
                case "reload" -> { cfg = Config.load(getDataFolder(), getLogger()); logs.cfg = cfg; initSets(); initCurrency(); initSecurity(); send(s, "PANOPTICON reloaded"); }
                case "lockdown" -> { if (a.length < 2) { send(s, "lockdown=" + lockdown); break; } lockdown = a[1].equalsIgnoreCase("on"); logs.append(LogManager.SECURITY, Log.line(ts(Instant.now()), "SECURITY", "HIGH", s.getName(), "LOCKDOWN " + (lockdown ? "ENGAGED" : "RELEASED"), Instant.now())); send(s, "lockdown " + (lockdown ? "ENGAGED" : "RELEASED")); }
                case "audit" -> tail(s, LogManager.AUDIT, a.length >= 2 ? a[1] : null, 40, "ADMIN AUDIT");
                case "security" -> tail(s, LogManager.SECURITY, a.length >= 2 ? a[1] : null, 40, "SECURITY");
                case "coords" -> coords(s, a);
                case "ips" -> ips(s, a);
                case "ip" -> need(s, a, 2, () -> { Player p = Bukkit.getPlayerExact(a[1]); send(s, p == null ? "not online" : p.getName() + " -> " + ipOf(p)); });
                case "session" -> need(s, a, 2, () -> session(s, a[1]));
                case "stats", "report", "dossier" -> need(s, a, 2, () -> send(s, dossier(findRecord(a[1]), Bukkit.getPlayerExact(a[1]))));
                case "anomalies" -> need(s, a, 2, () -> anomalies(s, a[1]));
                case "inventory" -> inventory(s, a);
                case "hotbar" -> need(s, a, 2, () -> hotbar(s, a[1]));
                case "ender" -> need(s, a, 2, () -> ender(s, a[1]));
                case "health" -> need(s, a, 2, () -> health(s, a[1]));
                case "effects" -> need(s, a, 2, () -> effects(s, a[1]));
                case "check" -> need(s, a, 2, () -> check(s, a[1]));
                case "whois" -> need(s, a, 2, () -> whois(s, a[1]));
                case "spawnpoint" -> need(s, a, 2, () -> spawnpoint(s, a[1]));
                case "spawns" -> need(s, a, 2, () -> spawnHistory(s, a[1]));
                case "currency", "wealth" -> need(s, a, 2, () -> currencyCmd(s, a[1]));
                case "flows" -> need(s, a, 2, () -> flowsCmd(s, a[1]));
                case "economy" -> economyReport(s);
                case "richest" -> richest(s);
                case "stashes" -> stashesCmd(s);
                case "clones" -> clonesCmd(s);
                case "dupes" -> tail(s, LogManager.DUPING, null, a.length >= 2 ? pi(a[1], 40, 1, 300) : 40, "DUPE DETECTIONS");
                case "supply" -> supplyCmd(s);
                case "near" -> near(s, a);
                case "containers" -> containersCmd(s, a);
                case "containerinfo" -> containerInfo(s, a);
                case "find", "nearest" -> findBlock(s, a);
                case "veins", "ore" -> veinCmd(s, a);
                case "infra", "infrastructure" -> infraCmd(s, a);
                case "scanstatus" -> scanStatus(s);
                case "xray" -> need(s, a, 2, () -> xrayReport(s, a[1]));
                case "combat" -> need(s, a, 2, () -> combatReport(s, a[1]));
                case "movement" -> need(s, a, 2, () -> movementReport(s, a[1]));
                case "farms" -> need(s, a, 2, () -> farmReport(s, a[1]));
                case "detections" -> tail(s, LogManager.DETECTIONS, a.length >= 2 && !a[1].matches("\\d+") ? a[1] : null, 40, "DETECTIONS");
                case "live", "trail" -> liveCmd(s, a);
                case "events" -> eventsCmd(s, a);
                case "recent" -> recent(s, a);
                case "alerts" -> tail(s, LogManager.ALERTS, a.length >= 2 && !a[1].matches("\\d+") ? a[1] : null, 40, "ALERTS");
                case "commands" -> need(s, a, 2, () -> tail(s, LogManager.COMMANDS, a[1], 60, "COMMANDS Â· " + a[1]));
                case "connections" -> tail(s, LogManager.CONNECTIONS, a.length >= 2 ? a[1] : null, 40, "CONNECTIONS");
                case "watchers" -> watchers(s);
                case "watch" -> need(s, a, 2, () -> watch(s, a[1]));
                case "search" -> search(s, a);
                case "dump" -> need(s, a, 2, () -> { String f = LogManager.fileFor(a[1]); if (f == null) err(s, "unknown file"); else tail(s, f, null, 200, f); });
                case "top" -> top(s, a);
                case "export" -> need(s, a, 2, () -> export(s, a[1]));
                case "cps" -> need(s, a, 2, () -> cpsCmd(s, a[1]));
                case "grief" -> need(s, a, 2, () -> grief(s, a[1]));
                case "alts" -> need(s, a, 2, () -> alts(s, a[1]));
                case "purge" -> purge(s);
                case "clear" -> { live.clear(); prevCounts.clear(); indexDirty.set(true); send(s, "live state cleared"); }
                case "ban" -> ban(s, a);
                case "unban" -> need(s, a, 2, () -> unban(s, a[1]));
                default -> err(s, "unknown subcommand â€” /panopticon help");
            }
            return true;
        }
        private void need(CommandSender s, String[] a, int n, Runnable r) { if (a.length < n) err(s, "need " + n + " args"); else r.run(); }
        @Override public List<String> onTabComplete(CommandSender s, Command c, String l, String[] a) {
            if (!s.hasPermission("panopticon.admin")) return List.of();
            List<String> subs = List.of("help","status","debug","perf","reload","lockdown","audit","security","coords","ips","ip","session",
                    "stats","report","anomalies","inventory","hotbar","ender","health","effects","check","whois","spawnpoint","spawns",
                    "currency","wealth","flows","economy","richest","stashes","clones","dupes","supply","near","containers","containerinfo",
                    "find","nearest","veins","infra","scanstatus","xray","combat","movement","farms","detections","live","trail","events",
                    "recent","alerts","commands","connections","watchers","watch","search","dump","top","export","cps","grief","alts","purge","clear","ban","unban");
            if (a.length == 1) return filter(subs, a[0]);
            if (a.length == 2) {
                String sub = a[0].toLowerCase(Locale.ROOT);
                if (sub.equals("dump")) return filter(Arrays.asList(LogManager.KEYS), a[1]);
                if (sub.equals("top")) return filter(List.of("playtime","joins","deaths","distance","kills","commands","detections","wealth"), a[1]);
                if (sub.equals("lockdown")) return filter(List.of("on","off"), a[1]);
                if (sub.equals("live") || sub.equals("trail")) { List<String> x = new ArrayList<>(names()); x.add("list"); return filter(x, a[1]); }
                return filter(names(), a[1]);
            }
            return List.of();
        }
        private List<String> filter(List<String> src, String pre) { String p = pre == null ? "" : pre.toLowerCase(Locale.ROOT); return src.stream().filter(x -> x.toLowerCase(Locale.ROOT).startsWith(p)).sorted().distinct().collect(Collectors.toList()); }
        private List<String> names() { List<String> o = new ArrayList<>(); for (Player p : Bukkit.getOnlinePlayers()) o.add(p.getName()); for (SessionRecord r : sessions.values()) if (r.name != null) o.add(r.name); return o; }
    }
    private void help(CommandSender s) {
        send(s, Log.section("PANOPTICON v" + VERSION + " Â· " + VENDOR) + "\n"
                + "  ECONOMY   currency <p> Â· flows <p> Â· economy Â· richest Â· stashes Â· supply Â· clones Â· dupes [n]\n"
                + "  DETECT    xray <p> Â· combat <p> Â· movement <p> Â· farms <p> Â· detections [p] Â· anomalies <p>\n"
                + "  WORLD     veins <p|x z> [r] Â· infra <p> [r] Â· scanstatus Â· find <p> <block> Â· containers <p> Â· containerinfo\n"
                + "  IDENTITY  alts <p> Â· whois <p> Â· ip <p> Â· ips Â· spawnpoint <p> Â· spawns <p>\n"
                + "  SECURITY  lockdown on|off Â· audit [n] Â· security [n] Â· watchers Â· watch <p>\n"
                + "  SUBJECT   report <p> Â· inventory <p> [full|history] Â· hotbar Â· ender Â· check Â· health Â· effects Â· cps Â· grief\n"
                + "  FORENSIC  commands <p> Â· connections Â· alerts Â· search <q> [file] Â· dump <file> Â· top <metric> Â· export <p>\n"
                + "  SYSTEM    status Â· debug Â· perf Â· reload Â· purge Â· clear Â· ban Â· unban\n");
    }
    private void status(CommandSender s) {
        double[] t = Bukkit.getTPS();
        send(s, Log.section("PANOPTICON v" + VERSION + " Â· " + VENDOR) + "\n"
                + String.format("  scheduler=%s uptime=%s mode=%s lockdown=%s allowlist=%d%n", schedulerMode, fmtDur(Duration.between(enabledAt, Instant.now())), degraded ? "DEGRADED" : "FULL", lockdown, allow.size())
                + String.format("  subjects=%d live=%d detections=%d events=%d dropped=%d%n", sessions.size(), live.size(), detections.get(), eventsSeen.get(), dropped.get())
                + String.format("  currency=%d materials Â· flows=%d Â· stashes=%d Â· clones=%d Â· hopper=%d%n", currency.size(), flows.size(), stashes.size(), prints.size(), hopperEvents.get())
                + String.format("  TPS %.2f/%.2f/%.2f Â· ioQueue=%d Â· scans=%d Â· supplyDrift=%s%n", t[0], t[1], t[2], io == null ? 0 : io.getQueue().size(), scans.size(), g(lastSupplyDrift))
                + "  logDir=" + logs.logDir() + "\n");
    }
    private void perf(CommandSender s) {
        double[] t = Bukkit.getTPS();
        Runtime rt = Runtime.getRuntime();
        send(s, Log.section("PERFORMANCE") + "\n"
                + String.format("  TPS %.2f/%.2f/%.2f  heap=%d/%dMB  guard=%s%n", t[0], t[1], t[2],
                (rt.totalMemory() - rt.freeMemory()) / 1048576, rt.maxMemory() / 1048576, degraded ? "DEGRADED" : "NOMINAL")
                + String.format("  events=%d hopper=%d currency records=%d ioQueue=%d scanQueue=%d dropped=%d%n",
                eventsSeen.get(), hopperEvents.get(), curSeq.get(), io == null ? 0 : io.getQueue().size(), scans.size(), dropped.get()));
    }
    private void debug(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("DIAGNOSTICS")).append('\n');
        sb.append("  commandMap=").append(commandMap == null ? "UNAVAILABLE" : "RESOLVED").append("  integrity=").append(cfg.logIntegrity).append('\n');
        sb.append("  detectors: xray combat reach movement inventory dupe farm alts currency supply clone merge spawn exit\n");
        Path ld = logs.logDir();
        if (ld != null) for (String f : LogManager.ALL) {
            Path p = ld.resolve(f); long size = 0;
            try { if (Files.exists(p)) size = Files.size(p); } catch (IOException ignored) {}
            sb.append(String.format("  [%s] %-24s %10d bytes%n", Files.exists(p) ? "x" : " ", f, size));
        }
        send(s, sb.toString());
    }
    private void coords(CommandSender s, String[] a) {
        if (a.length >= 2) { Player p = Bukkit.getPlayerExact(a[1]); send(s, p == null ? "not online" : fmtPos(p)); return; }
        StringBuilder sb = new StringBuilder(Log.section("ONLINE COORDINATES")).append('\n');
        for (Player p : Bukkit.getOnlinePlayers()) sb.append("  ").append(fmtPos(p)).append('\n');
        send(s, sb.toString());
    }
    private void ips(CommandSender s, String[] a) {
        StringBuilder sb = new StringBuilder(Log.section("ONLINE ADDRESSES")).append('\n');
        for (Player p : Bukkit.getOnlinePlayers()) sb.append(String.format("  %-16s %s%n", p.getName(), ipOf(p)));
        send(s, sb.toString());
    }
    private void session(CommandSender s, String n) {
        Player p = Bukkit.getPlayerExact(n); if (p == null) { err(s, "not online"); return; }
        SessionRecord r = sessions.get(p.getUniqueId()); if (r == null) { err(s, "no session"); return; }
        long cur = r.joinTime == null ? 0 : Duration.between(r.joinTime, Instant.now()).toMillis();
        send(s, String.format("%s joins=%d total=%s current=%s ip=%s wealth=%s detections=%d", r.name, r.joinCount,
                fmtDur(Duration.ofMillis(r.totalPlayMillis)), fmtDur(Duration.ofMillis(cur)), r.lastIp, g(r.wealthGold), r.detections));
    }
    private void anomalies(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("ANOMALIES Â· " + r.name)).append('\n');
        r.anomalyCounts.entrySet().stream().sorted(Map.Entry.<String,Integer>comparingByValue().reversed())
                .forEach(e -> sb.append(String.format("  %-26s %6d%n", e.getKey(), e.getValue())));
        send(s, r.anomalyCounts.isEmpty() ? "no anomalies" : sb.toString());
    }
    private void inventory(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: inventory <player> [full|history]"); return; }
        if (a[1].equalsIgnoreCase("all")) { for (Player p : Bukkit.getOnlinePlayers()) send(s, formatInventory(p, true)); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        if (a.length >= 3 && a[2].equalsIgnoreCase("history")) {
            SessionRecord r = sessions.get(p.getUniqueId());
            if (r == null || r.invHistory.isEmpty()) { err(s, "no snapshots"); return; }
            StringBuilder sb = new StringBuilder(Log.section("INVENTORY HISTORY Â· " + r.name)).append('\n');
            int i = 1; for (InvSnap sn : r.invHistory) sb.append("  â”€â”€ #").append(i++).append(" @ ").append(ts(sn.at())).append('\n').append(sn.serialized());
            send(s, sb.toString()); return;
        }
        send(s, formatInventory(p, a.length >= 3 && a[2].equalsIgnoreCase("full")));
    }
    private void hotbar(CommandSender s, String n) {
        Player p = Bukkit.getPlayerExact(n); if (p == null) { err(s, "not online"); return; }
        StringBuilder sb = new StringBuilder(Log.section("HOTBAR Â· " + n)).append('\n');
        for (int i = 0; i < 9; i++) slot(sb, "[" + i + "]", p.getInventory().getItem(i));
        slot(sb, "[OFF]", p.getInventory().getItemInOffHand());
        send(s, sb.toString());
    }
    private void ender(CommandSender s, String n) {
        Player p = Bukkit.getPlayerExact(n); if (p == null) { err(s, "not online"); return; }
        StringBuilder sb = new StringBuilder(); boolean any = false;
        Inventory in = p.getEnderChest();
        for (int i = 0; i < in.getSize(); i++) { ItemStack st = in.getItem(i); if (st != null && !st.getType().isAir()) { any = true; slot(sb, String.format("[E%02d]", i), st); } }
        send(s, any ? Log.section("ENDER Â· " + n) + "\n" + sb : n + " â€” ender empty");
    }
    private void health(CommandSender s, String n) { Player p = Bukkit.getPlayerExact(n); if (p == null) { err(s, "not online"); return; } send(s, String.format("%s health=%.1f food=%d sat=%.1f ping=%dms", n, p.getHealth(), p.getFoodLevel(), p.getSaturation(), p.getPing())); }
    private void effects(CommandSender s, String n) {
        Player p = Bukkit.getPlayerExact(n); if (p == null) { err(s, "not online"); return; }
        StringBuilder sb = new StringBuilder(Log.section("EFFECTS Â· " + n)).append('\n');
        for (PotionEffect e : p.getActivePotionEffects()) sb.append(String.format("  %-28s x%d %ds%n", e.getType().getKey().getKey(), e.getAmplifier() + 1, e.getDuration() / 20));
        send(s, sb.length() == 0 ? "no effects" : sb.toString());
    }
    private void check(CommandSender s, String n) {
        SessionRecord r = findRecord(n); Player p = Bukkit.getPlayerExact(n);
        if (r == null && p == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("CHECK Â· " + n)).append('\n');
        if (p != null) sb.append(String.format("  %s gamemode=%s health=%.1f ping=%dms%n", fmtPos(p), p.getGameMode(), p.getHealth(), p.getPing()));
        if (r != null) sb.append(body(r));
        send(s, sb.toString());
    }
    private void whois(CommandSender s, String n) { SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; } send(s, Log.section("WHOIS Â· " + r.name) + "\n  uuid: " + r.uuid + "\n  ip: " + r.lastIp + "\n" + body(r)); }
    private void spawnpoint(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        send(s, Log.section("SPAWNPOINT Â· " + r.name) + "\n  current: " + r.spawnPos + " dim=" + r.spawnDim + "\n  bed    : " + r.bedPos + " dim=" + r.bedDim + "\n");
    }
    private void spawnHistory(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("SPAWN HISTORY Â· " + r.name)).append('\n');
        sb.append(String.format("  %-24s %-20s %-20s %s%n", "TIMESTAMP", "COORDINATES", "DIMENSION", "CAUSE"));
        synchronized (r.spawns) { for (SpawnRec sr : r.spawns) sb.append(String.format("  %-24s %-20s %-20s %s%n", ts(sr.at()), sr.pos(), sr.dim(), sr.cause())); }
        send(s, sb.toString());
    }
    private void currencyCmd(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        Player p = Bukkit.getPlayerExact(n);
        Map<Material, Integer> counts = p != null ? playerCensus(p) : holdings.getOrDefault(r.uuid, Map.of());
        double w = wealth(counts);
        StringBuilder sb = new StringBuilder(Log.section("CURRENCY HOLDINGS Â· " + r.name)).append('\n');
        sb.append(String.format("  net worth %s   peak %s   inflow %s   outflow %s%n", g(w), g(r.wealthPeak), g(r.currencyInGold), g(r.currencyOutGold)));
        sb.append(String.format("  %-28s %8s %12s%n", "MATERIAL", "UNITS", "VALUE(g)"));
        sb.append("  ").append("â”€".repeat(52)).append('\n');
        counts.entrySet().stream().sorted((x, y) -> Double.compare(val(y.getKey(), y.getValue()), val(x.getKey(), x.getValue())))
                .forEach(e -> sb.append(String.format("  %-28s %8d %12s%n", low(e.getKey()), e.getValue(), g(val(e.getKey(), e.getValue())))));
        sb.append("  â”€â”€ channels â”€â”€\n");
        r.channelCounts.entrySet().stream().sorted(Map.Entry.<String,Integer>comparingByValue().reversed())
                .forEach(e -> sb.append(String.format("    %-20s %6d%n", e.getKey(), e.getValue())));
        send(s, sb.toString());
    }
    private void flowsCmd(CommandSender s, String n) {
        StringBuilder sb = new StringBuilder(Log.section("RESOURCE FLOWS Â· " + n)).append('\n');
        sb.append(String.format("  %-24s %-6s %8s %-26s %-12s %-14s %s%n", "TIMESTAMP", "DIR", "AMOUNT", "MATERIAL", "VALUE", "CHANNEL", "LOCATION"));
        sb.append("  ").append("â”€".repeat(126)).append('\n');
        List<Flow> copy;
        flowLock.lock(); try { copy = new ArrayList<>(flows); } finally { flowLock.unlock(); }
        int shown = 0;
        for (int i = copy.size() - 1; i >= 0 && shown < 80; i--) {
            Flow f = copy.get(i);
            if (f.actorName() == null || !f.actorName().toLowerCase(Locale.ROOT).contains(n.toLowerCase(Locale.ROOT))) continue;
            sb.append(String.format("  %-24s %-6s %8d %-26s %-12s %-14s %s%n", ts(Instant.ofEpochMilli(f.ts())), f.in() ? "IN" : "OUT", f.amount(), low(f.mat()), g(f.value()), f.channel(), f.loc()));
            shown++;
        }
        send(s, shown == 0 ? "no flows for " + n : sb.toString());
    }
    private void richest(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("WEALTH LEADERBOARD")).append('\n');
        sb.append(String.format("  %-4s %-18s %12s %12s %12s %12s%n", "#", "SUBJECT", "WEALTH", "PEAK", "INFLOW", "OUTFLOW"));
        sb.append("  ").append("â”€".repeat(78)).append('\n');
        int i = 1;
        for (SessionRecord r : sessions.values().stream().sorted(Comparator.comparingDouble((SessionRecord x) -> x.wealthGold).reversed()).limit(20).toList())
            sb.append(String.format("  %-4d %-18s %12s %12s %12s %12s%n", i++, r.name, g(r.wealthGold), g(r.wealthPeak), g(r.currencyInGold), g(r.currencyOutGold)));
        send(s, sb.toString());
    }
    private void stashesCmd(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("KNOWN STASHES Â· " + stashes.size())).append('\n');
        sb.append(String.format("  %-40s %12s %-16s %-24s %s%n", "CONTAINER", "VALUE", "LAST OWNER", "LAST SEEN", "CONTENTS"));
        sb.append("  ").append("â”€".repeat(130)).append('\n');
        stashes.values().stream().sorted(Comparator.comparingDouble((Stash x) -> x.value).reversed()).limit(40)
                .forEach(x -> sb.append(String.format("  %-40s %12s %-16s %-24s %s%n", x.key, g(x.value), x.lastOwner, ts(x.lastSeen), x.summary())));
        send(s, sb.length() == 0 ? "no stashes recorded" : sb.toString());
    }
    private void clonesCmd(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("CLONE FINGERPRINTS Â· " + prints.size())).append('\n');
        prints.values().stream().sorted(Comparator.comparingLong((Print x) -> x.ts).reversed()).limit(40)
                .forEach(x -> sb.append(String.format("  %-18s %-16s %6dx %-24s %-24s %s%n", x.fp, x.name, x.amount, low(x.mat), ts(Instant.ofEpochMilli(x.ts)), x.loc)));
        send(s, prints.isEmpty() ? "no fingerprints tracked" : sb.toString());
    }
    private void supplyCmd(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("SUPPLY ACCOUNTING")).append('\n');
        sb.append(String.format("  %-28s %12s %12s %12s%n", "MATERIAL", "CREATED", "DESTROYED", "NET"));
        sb.append("  ").append("â”€".repeat(68)).append('\n');
        supply.forEach((m, v) -> sb.append(String.format("  %-28s %12d %12d %12d%n", low(m), v[0], v[1], v[0] - v[1])));
        sb.append(String.format("  unaccounted drift: %s (alert threshold %s)%n", g(lastSupplyDrift), g(cfg.dupe.supplyDriftAlertGold)));
        send(s, sb.toString());
    }
    private void near(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: near <player> [radius]"); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        int rad = a.length >= 3 ? pi(a[2], 64, 1, 512) : 64;
        StringBuilder sb = new StringBuilder(Log.section("NEAR Â· " + p.getName())).append('\n');
        for (Player q : Bukkit.getOnlinePlayers()) {
            if (q == p || !q.getWorld().equals(p.getWorld())) continue;
            double d = q.getLocation().distance(p.getLocation());
            if (d <= rad) sb.append(String.format("  %-16s %8.1f blocks  %s%n", q.getName(), d, Log.coord(q.getLocation())));
        }
        send(s, sb.toString());
    }
    private void containersCmd(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: containers <player> [radius]"); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        int rad = a.length >= 3 ? pi(a[2], 16, 1, cfg.containersMaxRadius) : 16;
        Location o = p.getLocation(); World w = o.getWorld();
        StringBuilder sb = new StringBuilder(Log.section("CONTAINERS Â· " + p.getName() + " r=" + rad)).append('\n');
        int ox = o.getBlockX(), oy = o.getBlockY(), oz = o.getBlockZ(), n = 0;
        for (int dx = -rad; dx <= rad; dx++) for (int dy = -rad; dy <= rad; dy++) for (int dz = -rad; dz <= rad; dz++) {
            int x = ox + dx, y = oy + dy, z = oz + dz;
            if (y < w.getMinHeight() || y >= w.getMaxHeight() || !w.isChunkLoaded(x >> 4, z >> 4)) continue;
            Material m = w.getBlockAt(x, y, z).getType();
            if (containerMaterials.contains(m) && n++ < cfg.scanMaxResults) sb.append(String.format("  %-22s %7d,%5d,%7d%n", low(m), x, y, z));
        }
        send(s, n == 0 ? "none found" : sb.toString());
    }
    private void containerInfo(CommandSender s, String[] a) {
        if (a.length < 4) { err(s, "usage: containerinfo <x> <y> <z> [dim]"); return; }
        try {
            int x = Integer.parseInt(a[1]), y = Integer.parseInt(a[2]), z = Integer.parseInt(a[3]);
            String df = a.length >= 5 ? a[4] : null;
            StringBuilder sb = new StringBuilder();
            for (ContainerInfo ci : containers.values()) {
                if (ci.x != x || ci.y != y || ci.z != z || (df != null && !ci.dim.equals(df))) continue;
                Stash st = stashes.get(ci.key);
                sb.append(Log.section("CONTAINER " + ci.key)).append('\n')
                        .append("  type=").append(ci.type).append("  opens=").append(ci.openCount).append('\n')
                        .append("  first=").append(ci.firstName).append("  last=").append(ci.lastName).append(" @ ").append(ts(ci.lastOpenAt)).append('\n');
                if (st != null) sb.append("  value=").append(g(st.value)).append("  contents=").append(st.summary()).append('\n');
            }
            send(s, sb.length() == 0 ? "no record" : sb.toString());
        } catch (NumberFormatException e) { err(s, "integers required"); }
    }
    private void findBlock(CommandSender s, String[] a) {
        if (a.length < 3) { err(s, "usage: find <player> <block> [count]"); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        Material t = Material.matchMaterial(a[2].toUpperCase(Locale.ROOT));
        if (t == null || !t.isBlock()) { err(s, "unknown block"); return; }
        int count = a.length >= 4 ? pi(a[3], 10, 1, cfg.scanMaxResults) : 10;
        Location o = p.getLocation(); World w = o.getWorld();
        int max = Math.max(1, cfg.findMaxRadius), ox = o.getBlockX(), oy = o.getBlockY(), oz = o.getBlockZ(), found = 0;
        StringBuilder sb = new StringBuilder(Log.section("NEAREST " + low(t) + " Â· " + p.getName())).append('\n');
        for (int r = 0; r <= max && found < count; r++)
            for (int dx = -r; dx <= r; dx++) for (int dy = -r; dy <= r; dy++) for (int dz = -r; dz <= r; dz++) {
                if (Math.max(Math.abs(dx), Math.max(Math.abs(dy), Math.abs(dz))) != r) continue;
                int x = ox + dx, y = oy + dy, z = oz + dz;
                if (y < w.getMinHeight() || y >= w.getMaxHeight() || !w.isChunkLoaded(x >> 4, z >> 4)) continue;
                if (w.getBlockAt(x, y, z).getType() == t && found++ < count) sb.append(String.format("  %7d,%5d,%7d  %6.1f blocks%n", x, y, z, Math.sqrt(dx * dx + dy * dy + dz * dz)));
            }
        send(s, found == 0 ? "none within " + max : sb.toString());
    }
    private void veinCmd(CommandSender s, String[] a) {
        if (a.length >= 3) {
            try {
                int x = Integer.parseInt(a[1]), z = Integer.parseInt(a[2]);
                int r = a.length >= 4 ? pi(a[3], 32, 1, cfg.scanMaxRadius) : 32;
                World w = a.length >= 5 ? Bukkit.getWorld(a[4]) : Bukkit.getWorlds().get(0);
                if (w == null) { err(s, "unknown world"); return; }
                startScan(s, w, x, z, r, true); return;
            } catch (NumberFormatException ignored) {}
        }
        if (a.length < 2) { err(s, "usage: veins <player> [r] | veins <x> <z> [r] [world]"); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        Location l = p.getLocation();
        startScan(s, l.getWorld(), l.getBlockX(), l.getBlockZ(), a.length >= 3 ? pi(a[2], 32, 1, cfg.scanMaxRadius) : 32, true);
    }
    private void infraCmd(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: infra <player> [radius]"); return; }
        Player p = Bukkit.getPlayerExact(a[1]); if (p == null) { err(s, "not online"); return; }
        Location l = p.getLocation();
        startScan(s, l.getWorld(), l.getBlockX(), l.getBlockZ(), a.length >= 3 ? pi(a[2], 32, 1, cfg.scanMaxRadius) : 32, false);
    }
    private void scanStatus(CommandSender s) {
        scanLock.lock();
        try {
            StringBuilder sb = new StringBuilder(Log.section("SCAN QUEUE")).append('\n');
            if (scans.isEmpty()) sb.append("  idle\n");
            for (ScanJob j : scans) sb.append(String.format("  %-8s %-18s %d/%d chunks  center=%d,%d r=%d%n", j.veins ? "VEINS" : "INFRA", j.world.getName(), j.idx, j.chunks.size(), j.cx, j.cz, j.radius));
            send(s, sb.toString());
        } finally { scanLock.unlock(); }
    }
    private void xrayReport(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        Player p = Bukkit.getPlayerExact(n);
        Detect d = p == null ? detect.get(r.uuid) : detect.get(p.getUniqueId());
        StringBuilder sb = new StringBuilder(Log.section("X-RAY ANALYSIS Â· " + r.name)).append('\n');
        if (d != null) {
            int ores = d.oreCount(), st = d.stoneCount(), tot = ores + st;
            sb.append(String.format("  window=%ds ores=%d stone=%d ratio=%.3f (threshold %.3f)%n", cfg.xrayWindowSeconds, ores, st, tot == 0 ? 0 : (double) ores / tot, cfg.xrayOreRatio));
            d.oreTally().forEach((k, v) -> sb.append(String.format("    %-26s %5d%n", low(k), v)));
            sb.append("  recent ore coordinates:\n");
            for (String c : d.recentOreCoords(12)) sb.append("    ").append(c).append('\n');
        }
        sb.append("  lifetime ore breaks:\n");
        r.breaks.entrySet().stream().filter(e -> oreMaterials.contains(e.getKey())).sorted(Map.Entry.<Material,Integer>comparingByValue().reversed())
                .forEach(e -> sb.append(String.format("    %-26s %5d%n", low(e.getKey()), e.getValue())));
        sb.append("  ORE_RATIO=").append(r.anomalyCounts.getOrDefault("ORE_RATIO", 0)).append("  VEIN_CHAIN=").append(r.anomalyCounts.getOrDefault("VEIN_CHAIN", 0)).append('\n');
        send(s, sb.toString());
    }
    private void combatReport(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("COMBAT Â· " + r.name)).append('\n');
        sb.append(String.format("  kills=%d deaths=%d streak=%d dealt=%.1f taken=%.1f combatLogs=%d%n", r.kills, r.deaths, r.bestStreak, r.damageDealt, r.damageTaken, r.combatLogs));
        for (String k : List.of("REACH","INVALID_ANGLE","AIM_SNAP","NO_LINE_OF_SIGHT","HIT_RATE","MULTI_TARGET","HIT_RATIO","COMBAT_LOG","COMBAT_ESCAPE"))
            sb.append(String.format("  %-22s %5d%n", k, r.anomalyCounts.getOrDefault(k, 0)));
        send(s, sb.toString());
    }
    private void movementReport(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("MOVEMENT Â· " + r.name)).append('\n');
        sb.append(String.format("  distance=%.1f fly=%d riptide=%d boost=%d%n", r.distanceMoved, r.flyToggles, r.riptides, r.elytraBoosts));
        for (String k : List.of("STRAIGHT_LINE","REPEATED_DELTA","ACCELERATION","NOFALL","NO_KNOCKBACK","VEHICLE_SPEED","SPEED","OOB_Y"))
            sb.append(String.format("  %-22s %5d%n", k, r.anomalyCounts.getOrDefault(k, 0)));
        send(s, sb.toString());
    }
    private void farmReport(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        Player p = Bukkit.getPlayerExact(n);
        Detect d = p == null ? detect.get(r.uuid) : detect.get(p.getUniqueId());
        StringBuilder sb = new StringBuilder(Log.section("AUTOMATION Â· " + r.name)).append('\n');
        if (d != null) sb.append(String.format("  actions=%d radius=%.2f intervalSD=%.0fms mean=%.0fms%n", d.actionCount(), d.actionRadius(), d.intervalStddev(), d.intervalMean()));
        sb.append(String.format("  AUTOMATED_PATTERN=%d cpsPeak=%d swings=%d%n", r.anomalyCounts.getOrDefault("AUTOMATED_PATTERN", 0), r.cpsPeak, r.swings));
        send(s, sb.toString());
    }
    private void liveCmd(CommandSender s, String[] a) {
        if (a.length >= 2 && a[1].equalsIgnoreCase("list")) {
            StringBuilder sb = new StringBuilder(Log.section("LIVE Â· " + live.size())).append('\n');
            for (LiveState ls : live.values()) sb.append(String.format("  %-16s %-26s %-18s samples=%d%n", ls.name, ls.lastPos == null ? "?" : Log.coord(ls.lastPos), ls.lastDim, ls.sampleCount));
            send(s, sb.toString()); return;
        }
        if (a.length < 2) { err(s, "usage: live <player> [n]"); return; }
        LiveState ls = findLive(a[1]); if (ls == null) { err(s, "no live record"); return; }
        int n = a.length >= 3 ? pi(a[2], 20, 1, 200) : 20;
        List<PosSample> copy; synchronized (ls.ring) { copy = new ArrayList<>(ls.ring); }
        StringBuilder sb = new StringBuilder(Log.section("TRAIL Â· " + a[1])).append('\n');
        for (int i = Math.max(0, copy.size() - n); i < copy.size(); i++) { PosSample q = copy.get(i); sb.append(String.format("  %s %10.2f %9.2f %10.2f %s%n", ts(q.at()), q.loc().getX(), q.loc().getY(), q.loc().getZ(), q.dim())); }
        send(s, sb.toString());
    }
    private void eventsCmd(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: events <player> [n]"); return; }
        LiveState ls = findLive(a[1]); if (ls == null) { err(s, "no live record"); return; }
        int n = a.length >= 3 ? pi(a[2], 30, 1, 200) : 30;
        List<String> copy; synchronized (ls.eventRing) { copy = new ArrayList<>(ls.eventRing); }
        StringBuilder sb = new StringBuilder(Log.section("EVENTS Â· " + a[1])).append('\n');
        for (int i = Math.max(0, copy.size() - n); i < copy.size(); i++) sb.append(copy.get(i)).append('\n');
        send(s, sb.toString());
    }
    private void recent(CommandSender s, String[] a) {
        int n = a.length >= 2 ? pi(a[1], 25, 1, 200) : 25;
        List<String> all = new ArrayList<>();
        for (LiveState ls : live.values()) synchronized (ls.eventRing) { all.addAll(ls.eventRing); }
        all.sort(Comparator.reverseOrder());
        StringBuilder sb = new StringBuilder(Log.section("RECENT")).append('\n');
        for (int i = 0; i < Math.min(n, all.size()); i++) sb.append(all.get(i)).append('\n');
        send(s, all.isEmpty() ? "no activity" : sb.toString());
    }
    private void watchers(CommandSender s) {
        StringBuilder sb = new StringBuilder(Log.section("WATCHERS")).append('\n');
        for (Player p : Bukkit.getOnlinePlayers()) if (p.hasPermission("panopticon.admin")) sb.append(String.format("  %-16s %-16s %s%n", p.getName(), ipOf(p), Log.coord(p.getLocation())));
        sb.append("  watched subjects: ").append(watched.size()).append('\n');
        send(s, sb.toString());
    }
    private void watch(CommandSender s, String n) {
        Player p = Bukkit.getPlayerExact(n); SessionRecord r = findRecord(n);
        UUID id = p != null ? p.getUniqueId() : r == null ? null : r.uuid;
        if (id == null) { err(s, "no record"); return; }
        send(s, watched.remove(id) ? "unwatched " + n : "watching " + n);
        if (!watched.contains(id)) watched.add(id);
    }
    private void search(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: search <query> [file]"); return; }
        String q = a[1].toLowerCase(Locale.ROOT);
        List<String> keys = a.length >= 3 ? List.of(a[2]) : Arrays.asList(LogManager.KEYS);
        List<String> matches = new ArrayList<>();
        for (String k : keys) {
            String f = LogManager.fileFor(k); if (f == null) continue;
            for (String line : logs.searchStream(f, q, cfg.searchLineCap - matches.size(), cfg.searchMaxBytes)) { matches.add("[" + k + "] " + line); if (matches.size() >= cfg.searchLineCap) break; }
            if (matches.size() >= cfg.searchLineCap) break;
        }
        StringBuilder sb = new StringBuilder(Log.section("SEARCH Â· " + a[1])).append('\n');
        for (String m : matches) sb.append(m).append('\n');
        send(s, matches.isEmpty() ? "no matches" : sb.toString());
    }
    private void tail(CommandSender s, String file, String player, int n, String title) {
        List<String> lines = logs.tail(file, 8000, cfg.dumpTailBytes);
        List<String> pick = new ArrayList<>();
        for (String l : lines) {
            if (l.isBlank() || l.startsWith("â•") || l.startsWith(" PANOPTICON") || l.startsWith("#")) continue;
            if (player != null && !l.toLowerCase(Locale.ROOT).contains(player.toLowerCase(Locale.ROOT))) continue;
            pick.add(l);
        }
        StringBuilder sb = new StringBuilder(Log.section(title)).append('\n');
        for (int i = Math.max(0, pick.size() - n); i < pick.size(); i++) sb.append(pick.get(i)).append('\n');
        send(s, pick.isEmpty() ? "no entries" : sb.toString());
    }
    private void top(CommandSender s, String[] a) {
        if (a.length < 2) { err(s, "usage: top <metric>"); return; }
        String m = a[1].toLowerCase(Locale.ROOT);
        Comparator<SessionRecord> c = switch (m) {
            case "playtime" -> Comparator.comparingLong((SessionRecord r) -> r.totalPlayMillis).reversed();
            case "joins" -> Comparator.comparingInt((SessionRecord r) -> r.joinCount).reversed();
            case "deaths" -> Comparator.comparingInt((SessionRecord r) -> r.deaths).reversed();
            case "kills" -> Comparator.comparingInt((SessionRecord r) -> r.kills).reversed();
            case "commands" -> Comparator.comparingLong((SessionRecord r) -> r.commandsExecuted).reversed();
            case "detections" -> Comparator.comparingInt((SessionRecord r) -> r.detections).reversed();
            case "wealth" -> Comparator.comparingDouble((SessionRecord r) -> r.wealthGold).reversed();
            case "distance" -> Comparator.comparingDouble((SessionRecord r) -> r.distanceMoved).reversed();
            default -> null;
        };
        if (c == null) { err(s, "unknown metric"); return; }
        List<SessionRecord> all = new ArrayList<>(sessions.values()); all.sort(c);
        StringBuilder sb = new StringBuilder(Log.section("TOP Â· " + m)).append('\n');
        int i = 1;
        for (SessionRecord r : all) { if (i > 15) break; sb.append(String.format("  %2d. %-18s %s%n", i++, r.name, metric(r, m))); }
        send(s, sb.toString());
    }
    private String metric(SessionRecord r, String m) {
        return switch (m) {
            case "playtime" -> fmtDur(Duration.ofMillis(r.totalPlayMillis));
            case "distance" -> String.format("%.1f blocks", r.distanceMoved);
            case "wealth" -> g(r.wealthGold);
            case "joins" -> String.valueOf(r.joinCount);
            case "deaths" -> String.valueOf(r.deaths);
            case "kills" -> String.valueOf(r.kills);
            case "commands" -> String.valueOf(r.commandsExecuted);
            case "detections" -> String.valueOf(r.detections);
            default -> "?";
        };
    }
    private void purge(CommandSender s) {
        Set<UUID> online = new HashSet<>();
        for (Player p : Bukkit.getOnlinePlayers()) online.add(p.getUniqueId());
        int n = 0;
        for (UUID id : new ArrayList<>(live.keySet())) if (!online.contains(id)) { live.remove(id); logs.closeLive(id.toString()); n++; }
        prevCounts.keySet().removeIf(id -> !online.contains(id));
        heat.keySet().removeIf(id -> !online.contains(id));
        detect.keySet().removeIf(id -> !online.contains(id));
        indexDirty.set(true);
        send(s, "purged " + n + " offline states");
    }
    private void alts(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        StringBuilder sb = new StringBuilder(Log.section("ALT ANALYSIS Â· " + r.name)).append('\n');
        sb.append("  confidence: ").append(r.altConfidence).append("%\n");
        if (r.altEvidence != null) for (String e : r.altEvidence) sb.append("    â€¢ ").append(e).append('\n');
        for (String ip : r.knownIps) {
            Set<UUID> share = ipIndex.getOrDefault(ip, Set.of());
            sb.append("  ").append(ip).append("  shared-by=").append(share.size()).append('\n');
            for (UUID id : share) { SessionRecord o = sessions.get(id); if (o != null && !id.equals(r.uuid)) sb.append("      â†’ ").append(o.name).append('\n'); }
        }
        send(s, sb.toString());
    }
    private void export(CommandSender s, String n) {
        SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; }
        String rep = dossier(r, Bukkit.getPlayerExact(n));
        if (cfg.security.redactExports) rep = rep.replaceAll("\\b\\d{1,3}(\\.\\d{1,3}){3}\\b", "[REDACTED-IP]");
        String f = "dossier-" + n + "-" + System.currentTimeMillis() + ".log";
        final String body = rep;
        submitIo(() -> { try { Files.writeString(logs.logDir().resolve(f), body, StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING); } catch (IOException e) { getLogger().warning("export: " + e.getMessage()); } });
        send(s, "dossier exported â†’ " + logs.logDir().resolve(f));
    }
    private void cpsCmd(CommandSender s, String n) { SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; } send(s, String.format("%s swings=%d cpsPeak=%d commands=%d invalid=%d denied=%d tabs=%d", r.name, r.swings, r.cpsPeak, r.commandsExecuted, r.invalidCommands, r.deniedCommands, r.tabCompletes)); }
    private void grief(CommandSender s, String n) { SessionRecord r = findRecord(n); if (r == null) { err(s, "no record"); return; } send(s, String.format("%s tnt=%d ignite=%d hangBroken=%d crystals=%d stands=%d xfers=%d", r.name, r.tntPrimed, r.ignitions, r.hangingBroken, r.crystalsPlaced, r.armorStandSwaps, r.containerTransfers)); }
    private void ban(CommandSender s, String[] a) {
        if (a.length < 3) { err(s, "usage: ban <player> [duration] <reason>"); return; }
        String name = a[1];
        boolean hasDur = a[2].matches("(?i)\\d+[smhdw]|perm|permanent|forever");
        long ms = hasDur ? parseDuration(a[2]) : 0;
        if (hasDur && ms < 0) { err(s, "bad duration"); return; }
        StringBuilder rb = new StringBuilder();
        for (int i = hasDur ? 3 : 2; i < a.length; i++) { if (rb.length() > 0) rb.append(' '); rb.append(a[i]); }
        String reason = rb.length() == 0 ? "no reason" : rb.toString();
        Player online = Bukkit.getPlayerExact(name);
        OfflinePlayer t = online != null ? online : Bukkit.getOfflinePlayerIfCached(name);
        if (t == null) { err(s, "unknown player"); return; }
        PlayerProfile prof = Bukkit.createProfile(t.getUniqueId(), t.getName());
        Date exp = ms > 0 ? new Date(System.currentTimeMillis() + ms) : null;
        try { ((ProfileBanList) Bukkit.getBanList(BanList.Type.PROFILE)).addBan(prof, reason, exp, s.getName()); }
        catch (Throwable e) { err(s, "ban failed: " + e.getMessage()); return; }
        logs.append(LogManager.BANS, Log.line(ts(Instant.now()), "BAN", "HIGH", name, "by " + s.getName() + " â”‚ " + (exp == null ? "permanent" : "until " + exp) + " â”‚ " + reason, Instant.now()));
        if (online != null) online.kick(Component.text("Banned: " + reason));
        send(s, "banned " + name + " " + (exp == null ? "permanently" : fmtShort(ms)));
    }
    private void unban(CommandSender s, String n) {
        OfflinePlayer t = Bukkit.getOfflinePlayerIfCached(n);
        if (t == null) { err(s, "unknown player"); return; }
        try { ((ProfileBanList) Bukkit.getBanList(BanList.Type.PROFILE)).pardon(Bukkit.createProfile(t.getUniqueId(), t.getName()));
            logs.append(LogManager.BANS, Log.line(ts(Instant.now()), "UNBAN", "MED", n, "by " + s.getName(), Instant.now()));
            send(s, "unbanned " + n);
        } catch (Throwable e) { err(s, "unban failed"); }
    }
    private static long parseDuration(String s) {
        if (s == null || s.isBlank()) return -1;
        String t = s.toLowerCase(Locale.ROOT).trim();
        if (t.equals("perm") || t.equals("permanent") || t.equals("forever")) return 0;
        try {
            char u = t.charAt(t.length() - 1);
            long n = Long.parseLong(t.substring(0, t.length() - 1));
            if (n <= 0) return -1;
            return switch (u) { case 's' -> n * 1000L; case 'm' -> n * 60_000L; case 'h' -> n * 3_600_000L; case 'd' -> n * 86_400_000L; case 'w' -> n * 604_800_000L; default -> -1; };
        } catch (Throwable e) { return -1; }
    }
    private String dossier(SessionRecord r, Player p) {
        if (r == null) return "no record";
        StringBuilder sb = new StringBuilder(Log.section("DOSSIER Â· " + r.name + " Â· PANOPTICON " + VERSION)).append('\n');
        sb.append("  uuid=").append(r.uuid).append("  online=").append(p != null).append('\n').append(body(r));
        if (p != null) {
            sb.append("  â”€â”€ holdings â”€â”€\n");
            playerCensus(p).entrySet().stream().sorted((x, y) -> Double.compare(val(y.getKey(), y.getValue()), val(x.getKey(), x.getValue())))
                    .forEach(e -> sb.append(String.format("    %-26s %6d %12s%n", low(e.getKey()), e.getValue(), g(val(e.getKey(), e.getValue())))));
        }
        if (!r.anomalyCounts.isEmpty()) {
            sb.append("  â”€â”€ detections â”€â”€\n");
            r.anomalyCounts.entrySet().stream().sorted(Map.Entry.<String,Integer>comparingByValue().reversed())
                    .forEach(e -> sb.append(String.format("    %-26s %5d%n", e.getKey(), e.getValue())));
        }
        if (r.altConfidence > 0) sb.append("  alt confidence=").append(r.altConfidence).append("%\n");
        sb.append("  addresses: ").append(String.join(", ", r.knownIps)).append('\n');
        return sb.toString();
    }
    private String body(SessionRecord r) {
        return String.format("  joins=%d deaths=%d kills=%d streak=%d detections=%d combatLogs=%d%n", r.joinCount, r.deaths, r.kills, r.bestStreak, r.detections, r.combatLogs)
                + String.format("  playtime=%s distance=%.1f blocks%n", fmtDur(Duration.ofMillis(r.totalPlayMillis)), r.distanceMoved)
                + String.format("  WEALTH %s  peak %s  in %s  out %s  units in/out %d/%d%n", g(r.wealthGold), g(r.wealthPeak), g(r.currencyInGold), g(r.currencyOutGold), r.currencyInUnits, r.currencyOutUnits)
                + String.format("  commands=%d invalid=%d denied=%d tabs=%d swings=%d cpsPeak=%d xfers=%d%n", r.commandsExecuted, r.invalidCommands, r.deniedCommands, r.tabCompletes, r.swings, r.cpsPeak, r.containerTransfers)
                + String.format("  grief tnt=%d ignite=%d hang=%d crystal=%d | gamemode=%d fly=%d jumps=%d kicks=%d failedLogin=%d%n", r.tntPrimed, r.ignitions, r.hangingBroken, r.crystalsPlaced, r.gamemodeChanges, r.flyToggles, r.levelJumps, r.kicks, r.failedLogins)
                + "  lastIp=" + r.lastIp + "  spawn=" + r.spawnPos + " dim=" + r.spawnDim + (r.bedPos == null ? "" : "  bed=" + r.bedPos) + "\n"
                + (r.firstJoin == null ? "" : "  firstJoin=" + ts(r.firstJoin) + "\n");
    }
    private Heat heatOf(Player p) { UUID id = p.getUniqueId(); Heat h = heat.get(id); if (h == null) { h = new Heat(); Heat x = heat.putIfAbsent(id, h); if (x != null) h = x; } return h; }
    private Detect detectOf(Player p) { UUID id = p.getUniqueId(); Detect d = detect.get(id); if (d == null) { d = new Detect(); Detect x = detect.putIfAbsent(id, d); if (x != null) d = x; } return d; }
    private LiveState liveOf(Player p) { LiveState ls = live.computeIfAbsent(p.getUniqueId(), id -> { indexDirty.set(true); return new LiveState(id, p.getName()); }); ls.name = p.getName(); return ls; }
    private SessionRecord sessionOf(Player p) { SessionRecord r = sessions.computeIfAbsent(p.getUniqueId(), id -> new SessionRecord(id, p.getName())); r.name = p.getName(); return r; }
    private LiveState findLive(String n) { for (LiveState ls : live.values()) if (ls.name != null && ls.name.equalsIgnoreCase(n)) return ls; return null; }
    private SessionRecord findRecord(String n) { for (SessionRecord r : sessions.values()) if (r.name != null && r.name.equalsIgnoreCase(n)) return r; return null; }
    private static String ipOf(Player p) { return p.getAddress() != null && p.getAddress().getAddress() != null ? p.getAddress().getAddress().getHostAddress() : "?"; }
    private static String low(Material m) { return m.name().toLowerCase(Locale.ROOT); }
    private static String low(EntityType t) { return t.name().toLowerCase(Locale.ROOT); }
    private static String low(String s) { return s.toLowerCase(Locale.ROOT); }
    private static String ts(Instant i) { return i == null ? "-" : TS.format(i); }
    private static String fmtPos(Player p) { Location l = p.getLocation(); return p.getName() + " " + Log.coord(l) + " (" + l.getWorld().getName() + ")"; }
    private static int pi(String s, int def, int min, int max) { try { return Math.max(min, Math.min(max, Integer.parseInt(s))); } catch (NumberFormatException e) { return def; } }
    private void send(CommandSender s, String msg) { int size = Math.max(200, cfg.commandChunkChars); for (int i = 0; i < msg.length(); i += size) s.sendMessage(Component.text(msg.substring(i, Math.min(msg.length(), i + size)))); }
    private void err(CommandSender s, String m) { s.sendMessage(Component.text("[PANOPTICON] " + m)); }
    private static String sha(String s) {
        try { MessageDigest md = MessageDigest.getInstance("SHA-256"); byte[] b = md.digest(s.getBytes(StandardCharsets.UTF_8));
            StringBuilder sb = new StringBuilder(); for (byte x : b) sb.append(String.format("%02x", x)); return sb.toString();
        } catch (Exception e) { return "0000000000000000"; }
    }
    private static String serializeInventory(Player p) {
        StringBuilder sb = new StringBuilder();
        ItemStack[] st = p.getInventory().getStorageContents();
        for (int i = 0; i < st.length; i++) slot(sb, String.format("  [%02d]", i), st[i]);
        return sb.toString();
    }
    private static String formatInventory(Player p, boolean full) {
        StringBuilder sb = new StringBuilder(Log.section("INVENTORY Â· " + p.getName())).append('\n').append(serializeInventory(p));
        if (full) {
            sb.append("  â”€â”€ equipment â”€â”€\n");
            slot(sb, "  [OFF]", p.getInventory().getItemInOffHand());
            slot(sb, "  [HEAD]", p.getInventory().getHelmet()); slot(sb, "  [CHEST]", p.getInventory().getChestplate());
            slot(sb, "  [LEGS]", p.getInventory().getLeggings()); slot(sb, "  [BOOTS]", p.getInventory().getBoots());
        }
        return sb.toString();
    }
    private static void slot(StringBuilder sb, String pre, ItemStack st) {
        if (st == null || st.getType().isAir()) return;
        sb.append(pre).append(' ').append(low(st.getType())).append(" x").append(st.getAmount());
        ItemMeta meta = st.getItemMeta();
        if (meta != null) {
            if (meta.hasDisplayName()) sb.append(" name=\"").append(PlainTextComponentSerializer.plainText().serialize(meta.displayName())).append('"');
            if (meta instanceof Damageable d && st.getType().getMaxDurability() > 0) sb.append(" dmg=").append(d.getDamage()).append('/').append(st.getType().getMaxDurability());
        }
        Map<Enchantment, Integer> en = st.getEnchantments();
        if (!en.isEmpty()) { sb.append(" ench={"); boolean f = true; for (var e : en.entrySet()) { if (!f) sb.append(','); f = false; sb.append(e.getKey().getKey().getKey()).append(':').append(e.getValue()); } sb.append('}'); }
        sb.append('\n');
    }
    private static String fmtDur(Duration d) { return String.format("%dh%02dm%02ds", d.toHours(), d.toMinutesPart(), d.toSecondsPart()); }
    private static String fmtShort(long ms) { long s = ms / 1000; if (s >= 86400) return (s / 86400) + "d"; if (s >= 3600) return (s / 3600) + "h"; if (s >= 60) return (s / 60) + "m"; return s + "s"; }
    private static String shortDur(long s) { long h = s / 3600, m = (s % 3600) / 60, x = s % 60; if (h > 0) return String.format("%dh%02dm", h, m); if (m > 0) return String.format("%dm%02ds", m, x); return x + "s"; }
    private static String get(JsonObject o, String k) { return o.has(k) && !o.get(k).isJsonNull() ? o.get(k).getAsString() : null; }
    private static int i(JsonObject o, String k) { return o.has(k) && !o.get(k).isJsonNull() ? o.get(k).getAsInt() : 0; }
    private static long l(JsonObject o, String k) { return o.has(k) && !o.get(k).isJsonNull() ? o.get(k).getAsLong() : 0; }
    private static double d(JsonObject o, String k) { return o.has(k) && !o.get(k).isJsonNull() ? o.get(k).getAsDouble() : 0; }
    private static Instant inst(JsonObject o, String k) { String s = get(o, k); if (s == null) return null; try { return Instant.parse(s); } catch (Throwable t) { return null; } }
    private static final class Log {
        static String line(String stamp, String ch, String lvl, String subj, String msg, Instant now) {
            return String.format("[%s] [%-11s] [%-4s] %-16s â”‚ %s", stamp,
                    ch.length() > 11 ? ch.substring(0, 11) : ch, lvl,
                    subj == null ? "system" : subj.length() > 16 ? subj.substring(0, 16) : subj, msg);
        }
        static String pos(String stamp, String name, double x, double y, double z, String dim, double v) {
            return String.format("[%s] [%-11s] [%-4s] %-16s â”‚ X=%10.3f Y=%9.3f Z=%10.3f â”‚ %-18s â”‚ v=%6.2f", stamp, "POSITION", "INFO", name == null ? "?" : name, x, y, z, dim, v);
        }
        static String coord(Location l) { return l == null ? "-" : String.format(Locale.ROOT, "%.1f,%.1f,%.1f", l.getX(), l.getY(), l.getZ()); }
        static String at(Location l) { return l == null ? "-" : "at " + coord(l) + " dim=" + (l.getWorld() == null ? "?" : l.getWorld().getName()); }
        static String section(String t) { return "â•".repeat(4) + "[ " + t + " ]" + "â•".repeat(Math.max(4, 100 - t.length())); }
    }
    private static final Map<Character, String[]> GLYPH = new HashMap<>();
    static {
        GLYPH.put('P', new String[]{"â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ ", "â–ˆâ–ˆ    â–ˆâ–ˆ", "â–ˆâ–ˆ    â–ˆâ–ˆ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      "});
        GLYPH.put('A', new String[]{" â–„â–ˆâ–ˆâ–ˆâ–„  ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ "});
        GLYPH.put('N', new String[]{"â–ˆâ–ˆ    â–ˆâ–ˆ", "â–ˆâ–ˆâ–ˆ   â–ˆâ–ˆ", "â–ˆâ–ˆ â–ˆ  â–ˆâ–ˆ", "â–ˆâ–ˆ  â–ˆ â–ˆâ–ˆ", "â–ˆâ–ˆ   â–ˆâ–ˆâ–ˆ", "â–ˆâ–ˆ    â–ˆâ–ˆ"});
        GLYPH.put('O', new String[]{" â–„â–ˆâ–ˆâ–ˆâ–„  ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", "â–ˆâ–ˆ   â–ˆâ–ˆ ", " â–€â–ˆâ–ˆâ–ˆâ–€  "});
        GLYPH.put('T', new String[]{"â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   "});
        GLYPH.put('I', new String[]{"â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "   â–ˆâ–ˆ   ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ"});
        GLYPH.put('C', new String[]{" â–„â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", " â–€â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ"});
        GLYPH.put('E', new String[]{"â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ  ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ"});
        GLYPH.put('L', new String[]{"â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆ      ", "â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆ"});
        GLYPH.put('N', new String[]{"â–ˆâ–ˆ    â–ˆâ–ˆ", "â–ˆâ–ˆâ–ˆ   â–ˆâ–ˆ", "â–ˆâ–ˆ â–ˆ  â–ˆâ–ˆ", "â–ˆâ–ˆ  â–ˆ â–ˆâ–ˆ", "â–ˆâ–ˆ   â–ˆâ–ˆâ–ˆ", "â–ˆâ–ˆ    â–ˆâ–ˆ"});
    }
    private static String[] wordmark(String word) {
        String[] rows = new String[6];
        for (int r = 0; r < 6; r++) {
            StringBuilder sb = new StringBuilder();
            for (char c : word.toCharArray()) { String[] gl = GLYPH.get(c); sb.append(gl == null ? "        " : gl[r]).append(' '); }
            rows[r] = sb.toString();
        }
        return rows;
    }
    private static final String[] EYE = {
            "        â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„â–„        ",
            "     â–„â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–„     ",
            "   â–„â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–€â–€  â—  â–€â–€â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–„   ",
            "   â–€â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–„â–„     â–„â–„â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–€   ",
            "     â–€â–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–ˆâ–€     ",
            "        â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€â–€        "
    };
    private void powerUp() {
        var con = Bukkit.getConsoleSender();
        if (!cfg.fancyBanner) { getLogger().info("PANOPTICON v" + VERSION + " POWER UP â€” " + VENDOR); return; }
        String[] mark = wordmark("PANOPTICON");
        int w = mark[0].length() + 4;
        con.sendMessage(Component.text(""));
        con.sendMessage(Component.text("  â•”" + "â•".repeat(w) + "â•—").color(grad(0f)));
        for (String e : EYE) con.sendMessage(Component.text("  â•‘").color(grad(.1f)).append(Component.text(center(e, w)).color(TextColor.color(0x89DCEB))).append(Component.text("â•‘").color(grad(.1f))));
        con.sendMessage(Component.text("  â• " + "â•".repeat(w) + "â•£").color(grad(.2f)));
        for (int i = 0; i < mark.length; i++)
            con.sendMessage(Component.text("  â•‘").color(grad(i / 6f))
                    .append(Component.text(center(mark[i], w)).color(grad(i / 5f)))
                    .append(Component.text("â•‘").color(grad(i / 6f))));
        con.sendMessage(Component.text("  â• " + "â•".repeat(w) + "â•£").color(grad(.6f)));
        band(con, w, "GrayCore Technology", TextColor.color(0xE6E6FA), .7f);
        band(con, w, "ENTERPRISE INTELLIGENCE PLATFORM   Â·   VERSION " + VERSION, TextColor.color(0x9AA0A6), .8f);
        con.sendMessage(Component.text("  â•š" + "â•".repeat(w) + "â•").color(grad(1f)));
        con.sendMessage(Component.text(""));
        con.sendMessage(Component.text("  â”Œâ”€[ POWER UP SEQUENCE ]" + "â”€".repeat(Math.max(4, w - 20))).color(TextColor.color(0xCBA6F7)));
        boot(con, "core ledger", "ONLINE");
        boot(con, "currency intelligence (" + currency.size() + " materials)", "ARMED");
        boot(con, "dupe detectors (7 vectors)", "ARMED");
        boot(con, "behaviour detectors (xrayÂ·combatÂ·reachÂ·movementÂ·farm)", "ARMED");
        boot(con, "identity correlation (altsÂ·ipÂ·spawnÂ·bed)", "ARMED");
        boot(con, "world scanners (veinsÂ·infrastructure)", "READY");
        boot(con, "command interception (validÂ·invalidÂ·typed)", "ACTIVE");
        boot(con, "access control (allowlist=" + allow.size() + " lockdown=" + lockdown + ")", "SEALED");
        boot(con, "tamper-evident log chain", cfg.logIntegrity ? "ENABLED" : "DISABLED");
        boot(con, "io pipeline (2 threads, bounded queues)", "ONLINE");
        boot(con, "adaptive performance guard", cfg.perf.adaptiveGuard ? "ACTIVE" : "OFF");
        con.sendMessage(Component.text("  â””" + "â”€".repeat(w)).color(TextColor.color(0xCBA6F7)));
        con.sendMessage(Component.text(""));
        info(con, "VERSION", "v" + VERSION);
        info(con, "VENDOR", VENDOR);
        info(con, "JAVA", System.getProperty("java.version"));
        info(con, "SERVER", Bukkit.getVersion());
        info(con, "SCHEDULER", schedulerMode);
        info(con, "LOG DIR", String.valueOf(logs.logDir()));
        info(con, "LIVE DIR", String.valueOf(logs.liveDir()));
        con.sendMessage(Component.text("  " + "â”€".repeat(w)).color(TextColor.color(0x45475A)));
        con.sendMessage(Component.text("  â–°â–°â–°â–°â–°â–°â–°â–°â–°â–°  ALL SYSTEMS NOMINAL  â–°â–°â–°â–°â–°â–°â–°â–°â–°â–°").color(TextColor.color(0x69F0AE)));
        con.sendMessage(Component.text("           PANOPTICON IS WATCHING  Â·  ALL EYES OPEN").color(TextColor.color(0x94E2D5)));
        con.sendMessage(Component.text(""));
    }
    private void powerDown() {
        var con = Bukkit.getConsoleSender();
        if (!cfg.fancyBanner) return;
        String[] mark = wordmark("OFFLINE");
        int w = mark[0].length() + 4;
        con.sendMessage(Component.text("  â•”" + "â•".repeat(w) + "â•—").color(TextColor.color(0xF38BA8)));
        for (int i = 0; i < mark.length; i++)
            con.sendMessage(Component.text("  â•‘").color(TextColor.color(0xF38BA8)).append(Component.text(center(mark[i], w)).color(TextColor.color(0xEBA0AC))).append(Component.text("â•‘").color(TextColor.color(0xF38BA8))));
        con.sendMessage(Component.text("  â• " + "â•".repeat(w) + "â•£").color(TextColor.color(0xF38BA8)));
        band(con, w, "GrayCore Technology", TextColor.color(0xE6E6FA), .7f);
        band(con, w, "ledger sealed Â· " + curSeq.get() + " currency records Â· " + detections.get() + " detections", TextColor.color(0x9AA0A6), .8f);
        con.sendMessage(Component.text("  â•š" + "â•".repeat(w) + "â•").color(TextColor.color(0xF38BA8)));
    }
    private void band(CommandSender con, int w, String text, TextColor col, float t) {
        con.sendMessage(Component.text("  â•‘").color(grad(t)).append(Component.text(center(text, w)).color(col)).append(Component.text("â•‘").color(grad(t))));
    }
    private void boot(CommandSender con, String what, String state) {
        String left = "  â”‚ â–¸ " + what + " ";
        int dots = Math.max(3, 62 - left.length());
        con.sendMessage(Component.text(left).color(TextColor.color(0xBAC2DE))
                .append(Component.text(".".repeat(dots) + " ").color(TextColor.color(0x585B70)))
                .append(Component.text("[" + state + "]").color(state.equals("DISABLED") || state.equals("OFF") ? TextColor.color(0xF9E2AF) : TextColor.color(0xA6E3A1))));
    }
    private void info(CommandSender con, String k, String v) {
        con.sendMessage(Component.text(String.format("   %-11s ", k)).color(TextColor.color(0x7F849C)).append(Component.text(v).color(TextColor.color(0x89DCEB))));
    }
    private static String center(String s, int w) { if (s.length() >= w) return s.substring(0, w); int l = (w - s.length()) / 2; return " ".repeat(l) + s + " ".repeat(w - s.length() - l); }
    private static TextColor grad(float t) {
        return TextColor.color((int) (0x22 + (0xB4 - 0x22) * t), (int) (0xD3 + (0xBE - 0xD3) * t), (int) (0xEE + (0xFE - 0xEE) * t));
    }
    private static final class Heat { long lastInteract, lastSprint, lastSneak, lastHeld, lastVehicle; int swings, cmds; }
    private static final class Agg { final String src, dst; final Material mat; int amount, count; long last; Agg(String s, String d, Material m) { src = s; dst = d; mat = m; } }
    private static final class Stash {
        final String key, dim; final int x, y, z; Map<Material, Integer> contents = new EnumMap<>(Material.class);
        double value; Instant lastSeen; String lastOwner = "-";
        Stash(String k, Location l) { key = k; dim = l.getWorld().getName(); x = l.getBlockX(); y = l.getBlockY(); z = l.getBlockZ(); }
        String summary() { StringBuilder sb = new StringBuilder(); contents.entrySet().stream().sorted(Map.Entry.<Material,Integer>comparingByValue().reversed()).limit(4).forEach(e -> sb.append(low(e.getKey())).append('x').append(e.getValue()).append(' ')); return sb.toString().trim(); }
    }
    private record Print(String fp, UUID owner, String name, long ts, String loc, Material mat, int amount) {}
    private record Flow(long ts, UUID actor, String actorName, String counterparty, Material mat, int amount, boolean in, String channel, String loc, String dim, double value) {}
    private record LedgerEntry(UUID uuid, String name, Material mat, int amount, long ts, double x, double y, double z, boolean gain) {}
    private record IpRecord(String ip, Instant at) {}
    private record SpawnRec(String pos, String dim, String cause, Instant at) {}
    private record InvSnap(Instant at, String serialized) {}
    private record PosSample(Instant at, Location loc, String dim) {}
    private record Vec3(int x, int y, int z) {
        Vec3[] neighbors() { return new Vec3[]{ new Vec3(x+1,y,z), new Vec3(x-1,y,z), new Vec3(x,y+1,z), new Vec3(x,y-1,z), new Vec3(x,y,z+1), new Vec3(x,y,z-1) }; }
    }
    private static final class Vein {
        final Material mat; final List<Vec3> cells; int minY = Integer.MAX_VALUE, maxY = Integer.MIN_VALUE, minX = Integer.MAX_VALUE, maxX = Integer.MIN_VALUE, minZ = Integer.MAX_VALUE, maxZ = Integer.MIN_VALUE;
        double sx, sy, sz;
        Vein(Material m, List<Vec3> c) { mat = m; cells = c; for (Vec3 v : c) { sx += v.x(); sy += v.y(); sz += v.z(); minY = Math.min(minY, v.y()); maxY = Math.max(maxY, v.y()); minX = Math.min(minX, v.x()); maxX = Math.max(maxX, v.x()); minZ = Math.min(minZ, v.z()); maxZ = Math.max(maxZ, v.z()); } }
        String centroid() { return String.format("%.0f,%.0f,%.0f", sx / cells.size(), sy / cells.size(), sz / cells.size()); }
        String bounds() { return minX + "," + minY + "," + minZ + " â†’ " + maxX + "," + maxY + "," + maxZ; }
    }
    private static final class Infra {
        final String key; final int x, z; int total; String kind = "activity", anchor = "-";
        final Map<Material, Integer> counts = new LinkedHashMap<>();
        Infra(String k, int x, int z) { key = k; this.x = x; this.z = z; }
        void add(Material m, int wx, int y, int wz) { counts.merge(m, 1, Integer::sum); total++; if (anchor.equals("-") || m == Material.CHEST || m == Material.BEACON || m == Material.SPAWNER) anchor = wx + "," + y + "," + wz; }
        void classify(int min) {
            int cont = 0, rails = 0, farm = 0, portals = 0, beds = 0, util = 0;
            for (var e : counts.entrySet()) {
                String n = e.getKey().name();
                if (n.contains("CHEST") || n.contains("BARREL") || n.contains("SHULKER") || n.equals("HOPPER")) cont += e.getValue();
                if (n.contains("RAIL")) rails += e.getValue();
                if (n.equals("FARMLAND") || n.equals("COMPOSTER") || n.contains("CAULDRON")) farm += e.getValue();
                if (n.contains("PORTAL") || n.equals("RESPAWN_ANCHOR") || n.equals("OBSIDIAN")) portals += e.getValue();
                if (n.contains("BED")) beds += e.getValue();
                if (n.contains("FURNACE") || n.equals("SMOKER") || n.contains("ANVIL") || n.equals("ENCHANTING_TABLE") || n.equals("BREWING_STAND")) util += e.getValue();
            }
            if (counts.containsKey(Material.BEACON)) kind = "beacon site";
            else if (counts.containsKey(Material.SPAWNER)) kind = "spawner farm";
            else if (rails >= min && rails > cont) kind = "rail network";
            else if (farm >= min && farm > cont) kind = "crop farm";
            else if (portals >= 2) kind = "portal hub";
            else if (cont >= min * 2) kind = "storage hub";
            else if (util >= min) kind = "workshop";
            else if (beds > 0 && cont > 0) kind = "base";
            else kind = "structure";
        }
        String composition() { StringBuilder sb = new StringBuilder(); counts.entrySet().stream().sorted(Map.Entry.<Material,Integer>comparingByValue().reversed()).limit(4).forEach(e -> sb.append(low(e.getKey())).append('x').append(e.getValue()).append(' ')); return sb.toString().trim(); }
    }
    private record Snap(int cx, int cz, ChunkSnapshot snap) {}
    private static final class ScanJob {
        final CommandSender sender; final World world; final List<int[]> chunks; final boolean veins; final int cx, cz, radius;
        final List<Snap> snaps = new ArrayList<>(); int idx;
        ScanJob(CommandSender s, World w, List<int[]> c, boolean v, int cx, int cz, int r) { sender = s; world = w; chunks = c; veins = v; this.cx = cx; this.cz = cz; radius = r; }
    }
    private static final class Detect {
        final Map<String, Long> cooldowns = new ConcurrentHashMap<>();
        final Deque<long[]> breaks = new ArrayDeque<>();
        final Deque<Object[]> breakMeta = new ArrayDeque<>();
        int chainLen; long chainTs; int chainX, chainY, chainZ;
        long lastCombatAt, lastHurtAt, kbCheckAt, lastContainerAt; String lastCombatWith; double kbX, kbZ;
        final Deque<long[]> hits = new ArrayDeque<>(); final Deque<UUID> targets = new ArrayDeque<>(); final Deque<Double> angles = new ArrayDeque<>();
        int swingWindow;
        double mx, my, mz, lastSpeed, fall;
        final Deque<double[]> dirs = new ArrayDeque<>(), deltas = new ArrayDeque<>(), actions = new ArrayDeque<>();
        final Map<UUID, Long> links = new ConcurrentHashMap<>();
        synchronized void pushBreak(long ts, boolean ore, boolean stone, Material m, int x, int y, int z, int win) {
            breaks.addLast(new long[]{ts, ore ? 1 : 0, stone ? 1 : 0}); breakMeta.addLast(new Object[]{ts, m, x, y, z});
            long cut = ts - win * 1000L;
            while (!breaks.isEmpty() && breaks.peekFirst()[0] < cut) breaks.removeFirst();
            while (!breakMeta.isEmpty() && (long) breakMeta.peekFirst()[0] < cut) breakMeta.removeFirst();
        }
        synchronized int oreCount() { int n = 0; for (long[] b : breaks) n += (int) b[1]; return n; }
        synchronized int stoneCount() { int n = 0; for (long[] b : breaks) n += (int) b[2]; return n; }
        synchronized Map<Material, Integer> oreTally() { Map<Material, Integer> m = new LinkedHashMap<>(); for (Object[] o : breakMeta) if (oreStatic.contains((Material) o[1])) m.merge((Material) o[1], 1, Integer::sum); return m; }
        synchronized List<String> recentOreCoords(int n) { List<String> out = new ArrayList<>(); Iterator<Object[]> it = breakMeta.descendingIterator(); while (it.hasNext() && out.size() < n) { Object[] o = it.next(); if (!oreStatic.contains((Material) o[1])) continue; out.add(low((Material) o[1]) + " @ " + o[2] + "," + o[3] + "," + o[4]); } return out; }
        synchronized void chain(long ts, int x, int y, int z, int sec, int dist) {
            if (chainTs > 0 && ts - chainTs <= sec * 1000L && Math.abs(x - chainX) <= dist && Math.abs(y - chainY) <= dist && Math.abs(z - chainZ) <= dist) chainLen++; else chainLen = 1;
            chainTs = ts; chainX = x; chainY = y; chainZ = z;
        }
        synchronized void pushHit(long ts, UUID t, int win) { hits.addLast(new long[]{ts}); targets.addLast(t); long cut = ts - win * 1000L; while (!hits.isEmpty() && hits.peekFirst()[0] < cut) { hits.removeFirst(); targets.removeFirst(); } }
        synchronized int hitCount() { return hits.size(); }
        synchronized int hitsPerSecond() { long now = System.currentTimeMillis(); int n = 0; for (long[] h : hits) if (now - h[0] <= 1000) n++; return n; }
        synchronized int distinctTargets() { return new HashSet<>(targets).size(); }
        synchronized void pushAngle(double a) { angles.addLast(a); while (angles.size() > 20) angles.removeFirst(); }
        synchronized int angleSnapCount() { int n = 0; for (double a : angles) if (a > 45) n++; return n; }
        synchronized void clearAngles() { angles.clear(); }
        synchronized void pushDir(double ux, double uz, int cap) { dirs.addLast(new double[]{ux, uz}); while (dirs.size() > cap) dirs.removeFirst(); }
        synchronized int dirCount() { return dirs.size(); }
        synchronized double dirVariance() { if (dirs.size() < 3) return -1; double sx = 0, sz = 0; for (double[] d : dirs) { sx += d[0]; sz += d[1]; } sx /= dirs.size(); sz /= dirs.size(); double v = 0; for (double[] d : dirs) v += (d[0]-sx)*(d[0]-sx) + (d[1]-sz)*(d[1]-sz); return v / dirs.size(); }
        synchronized void pushDelta(double dx, double dz, int cap) { deltas.addLast(new double[]{dx, dz}); while (deltas.size() > cap) deltas.removeFirst(); }
        synchronized int repeatCount(double tol) { if (deltas.isEmpty()) return 0; double[] l = deltas.peekLast(); int n = 0; for (double[] d : deltas) if (Math.abs(d[0]-l[0]) <= tol && Math.abs(d[1]-l[1]) <= tol) n++; return n; }
        synchronized void clearDeltas() { deltas.clear(); }
        synchronized void pushAction(long ts, double x, double y, double z) { actions.addLast(new double[]{ts, x, y, z}); while (actions.size() > 64) actions.removeFirst(); }
        synchronized void trimActions(long cut) { while (!actions.isEmpty() && actions.peekFirst()[0] < cut) actions.removeFirst(); }
        synchronized int actionCount() { return actions.size(); }
        synchronized double actionRadius() { if (actions.isEmpty()) return 0; double sx=0,sy=0,sz=0; for (double[] a : actions) { sx+=a[1]; sy+=a[2]; sz+=a[3]; } sx/=actions.size(); sy/=actions.size(); sz/=actions.size(); double m=0; for (double[] a : actions) m = Math.max(m, Math.sqrt((a[1]-sx)*(a[1]-sx)+(a[2]-sy)*(a[2]-sy)+(a[3]-sz)*(a[3]-sz))); return m; }
        synchronized double intervalMean() { if (actions.size() < 2) return -1; double s=0,p=-1; int n=0; for (double[] a : actions) { if (p>=0) { s+=a[0]-p; n++; } p=a[0]; } return n==0?-1:s/n; }
        synchronized double intervalStddev() { double m = intervalMean(); if (m<0) return -1; double s=0,p=-1; int n=0; for (double[] a : actions) { if (p>=0) { double x=(a[0]-p)-m; s+=x*x; n++; } p=a[0]; } return n==0?-1:Math.sqrt(s/n); }
        synchronized void clearActions() { actions.clear(); }
        void link(UUID o, long t) { links.put(o, t); }
        boolean linkedRecently(UUID o, long t) { Long x = links.get(o); return x != null && t - x <= 60_000; }
    }
    private static final class LiveState {
        final UUID uuid; volatile String name;
        final StringBuilder posBuffer = new StringBuilder(512), eventBuffer = new StringBuilder(512);
        final ReentrantLock bufLock = new ReentrantLock();
        final Deque<PosSample> ring = new ArrayDeque<>(); final Deque<String> eventRing = new ArrayDeque<>();
        volatile Location lastPos; volatile String lastDim;
        volatile Instant lastSeen, lastFileWrite, lastAlertAt;
        volatile int sampleCount; volatile boolean metaDirty;
        LiveState(UUID u, String n) { uuid = u; name = n; }
        void appendPos(String s) { append(posBuffer, s); }
        void appendEvent(String s) { append(eventBuffer, s); synchronized (eventRing) { eventRing.addLast(s); while (eventRing.size() > 250) eventRing.removeFirst(); } }
        private void append(StringBuilder sb, String s) { bufLock.lock(); try { if (sb.length() > MAX_BUFFER_CHARS) { int c = sb.indexOf("\n", sb.length()/2); sb.delete(0, c < 0 ? sb.length()/2 : c+1); } sb.append(s).append('\n'); } finally { bufLock.unlock(); } }
        String drainPos() { return drain(posBuffer); }
        String drainEvents() { return drain(eventBuffer); }
        private String drain(StringBuilder sb) { bufLock.lock(); try { if (sb.length()==0) return null; String o = sb.toString(); sb.setLength(0); return o; } finally { bufLock.unlock(); } }
    }
    private static final class SessionRecord {
        final UUID uuid; volatile String name;
        volatile Instant joinTime, lastSeen, lastLeave, firstJoin;
        volatile long totalPlayMillis, xpGained, blocksBroken, blocksPlaced, commandsExecuted, tabCompletes, swings, containerTransfers, currencyInUnits, currencyOutUnits;
        volatile int joinCount, deaths, kills, killstreak, bestStreak, trades, cpsPeak, invalidCommands, deniedCommands, clientCommandLists;
        volatile int tntPrimed, ignitions, hangingPlaced, hangingBroken, entitiesPlaced, crystalsPlaced, armorStandSwaps;
        volatile int gamemodeChanges, flyToggles, levelJumps, kicks, failedLogins, riptides, elytraBoosts, detections, combatLogs, altConfidence;
        volatile double distanceMoved, damageDealt, damageTaken, wealthGold, wealthPeak, currencyInGold, currencyOutGold;
        volatile long lastWealthAlert;
        volatile String lastIp, lastDim, lastDeathCause, spawnPos, spawnDim, bedPos, bedDim;
        volatile Location lastPos, lastLoginPos, lastLogoutPos, lastDeathPos;
        volatile String lastLoginDim, lastLogoutDim, lastDeathDim;
        volatile Instant lastLoginAt, lastLogoutAt, lastDeathAt, lastSignificantMove;
        volatile List<String> altEvidence;
        final Set<String> knownIps = ConcurrentHashMap.newKeySet();
        final Deque<IpRecord> ipHistory = new ArrayDeque<>(); final Deque<SpawnRec> spawns = new ArrayDeque<>();
        final Map<String, Integer> beds = new ConcurrentHashMap<>(), anomalyCounts = new ConcurrentHashMap<>(), channelCounts = new ConcurrentHashMap<>();
        final Map<Material, Integer> breaks = new ConcurrentHashMap<>();
        final Deque<InvSnap> invHistory = new ArrayDeque<>();
        SessionRecord(UUID u, String n) { uuid = u; name = n; }
    }
    private static final class ContainerInfo {
        final String key, dim, type; final int x, y, z;
        volatile UUID firstOpener, lastOpener; volatile String firstName, lastName; volatile Instant lastOpenAt; volatile int openCount;
        ContainerInfo(String k, String d, Location l, Material t) { key = k; dim = d; type = low(t); x = l.getBlockX(); y = l.getBlockY(); z = l.getBlockZ(); }
    }
    public static final class Config {
        public String logDir = "panopticon-logs", liveDir = "panopticon-live";
        public int maxLogFileMB = 100, logRetentionCount = 12; public boolean logIntegrity = true;
        public int coordIntervalSeconds = 60, coordTeleportThreshold = 1000, afkThresholdSeconds = 300, speedSuspicionBlocksPerSecond = 50;
        public int liveFlushIntervalSeconds = 5, liveHistoryCap = 500, liveIdleHeartbeatSeconds = 30;
        public int sessionPersistIntervalSeconds = 300, inventoryHistoryDepth = 4, ipHistoryCap = 24, spawnHistoryCap = 16;
        public int commandChunkChars = 4000, searchLineCap = 100, searchMaxBytes = 8_388_608, dumpTailBytes = 131_072;
        public int ioQueueCapacity = 40_000, maxOpenLiveFiles = 128;
        public String commandLogStyle = "detailed"; public boolean logCommandResolution = true, logClientCommandList = true;
        public Security security = new Security();
        public Currency currency = new Currency();
        public Dupe dupe = new Dupe();
        public Perf perf = new Perf();
        public int scanChunksPerTick = 2, scanMaxRadius = 48, scanMaxResults = 200, scanMaxOreCells = 40_000;
        public int veinMinSize = 3, infraCellSize = 16, infraMinBlocks = 4, findMaxRadius = 24, containersMaxRadius = 32;
        public boolean logIps = true, logCoords = true, logActivity = true, logSessions = true, logChat = true, logDeaths = true;
        public boolean logLoginLocs = true, logLogoutLocs = true, logDeathLocs = true, logLive = true, logAlerts = true, logEvents = true;
        public boolean logCommands = true, logConnections = true, logTabComplete = true, logPrelogin = true;
        public boolean logInteract = true, logContainerTransfers = true, logCps = true, logGrief = true;
        public boolean logMovementAbilities = true, logHeals = true, logGameMode = true, logLevel = true, logFlight = true;
        public boolean logSprintSneak = false, logHeld = true, logSpawnpoints = true, logItemLifecycle = true, logVehicleSpeed = true;
        public boolean detectXray = true; public int xrayWindowSeconds = 300, xrayMinOres = 8, xrayMinStone = 4, xrayChainSeconds = 6, xrayChainDistance = 6; public double xrayOreRatio = 0.28;
        public boolean detectCombatLog = true; public int combatTagSeconds = 15;
        public boolean detectReach = true, detectNoLineOfSight = true;
        public double reachMaxDistance = 3.6, reachCreativeMaxDistance = 4.6, reachMaxAngle = 65.0, reachHitRatio = 0.82;
        public int reachMinSwings = 12, reachHitsPerSecond = 9, reachMultiTargets = 4, reachWindowSeconds = 10;
        public boolean detectMovement = true; public int movementWindow = 12, movementRepeatCount = 6;
        public double movementStraightVariance = 0.06, movementStraightMinSpeed = 7.0, movementRepeatDeltaTolerance = 0.02;
        public double movementMaxAcceleration = 22.0, movementNoFallDistance = 5.0, movementNoKnockbackDelta = 0.08, vehicleSpeedThreshold = 24.0;
        public boolean detectInventoryForensics = true; public int unexplainedWealthThreshold = 8;
        public boolean detectFarms = true; public double farmStationaryRadius = 2.5; public int farmMinActions = 12, farmIntervalStddevMs = 220, farmWindowSeconds = 180;
        public boolean detectAlts = true; public int altJoinProximitySeconds = 120, altConfidenceAlert = 55; public double altNameSimilarity = 0.72;
        public int interactThrottleMs = 750, sprintThrottleMs = 2000, heldThrottleMs = 500;
        public int cpsAlertThreshold = 18, cmdRateAlertThreshold = 8, levelJumpAlertThreshold = 10, maxCommandLogChars = 0;
        public boolean containerTransferAlert = true; public int detectorCooldownSeconds = 45;
        public boolean sharedIpFlag = true, persistSessions = true, alertsEnabled = true;
        public int alertSpeedBlocksPerSecond = 100, alertCooldownSeconds = 60, alertBigLossThreshold = 16;
        public List<String> alertAllowedDims = new ArrayList<>();
        public boolean fancyBanner = true, prettyLogs = true;
        boolean detectDuping() { return dupe.enabled; }
        public static final class Security {
            public List<String> adminUuids = new ArrayList<>();
            public boolean requireRootForSensitive = true, allowRcon = false, allowCommandBlocks = false;
            public boolean logAdminQueries = true, logDeniedAccess = true;
            public int queryRateLimitPerMinute = 90;
            public boolean lockdownOnStart = false, redactExports = false;
        }
        public static final class Currency {
            public boolean enabled = true; public String baseUnit = "GOLD_INGOT";
            public int hopperFlushSeconds = 10, hopperSignificantAmount = 32, hopperAggCap = 4096, flowLedgerCap = 4096, reportIntervalMinutes = 30;
            public double wealthAlertGold = 2000, unexplainedGoldThreshold = 64, stashAlertGold = 5000;
            public boolean trackNestedContainers = true, logEveryTransfer = true;
            public Map<String, Double> values = new LinkedHashMap<>();
        }
        public static final class Dupe {
            public boolean enabled = true; public int mirrorWindowSeconds = 30, mirrorAmountTolerance = 4, ledgerCap = 1024;
            public boolean containerConservation = true; public double containerMinGold = 16;
            public boolean cloneFingerprints = true; public int cloneWindowSeconds = 300;
            public int mergeStormCount = 12, mergeStormSeconds = 5, spawnDuplicateCount = 3, spawnDuplicateSeconds = 2, exitWindowMs = 1500;
            public double supplyDriftAlertGold = 512;
        }
        public static final class Perf { public boolean adaptiveGuard = true; public double tpsFloor = 18.0; public int degradeMultiplier = 2; public boolean logPerformance = true; }
        static Config load(File df, java.util.logging.Logger log) {
            File f = new File(df, "config.json");
            try {
                if (f.exists()) { Config c = GSON.fromJson(Files.readString(f.toPath()), Config.class); if (c != null) { c.validate(); return c; } }
                Config c = new Config(); c.defaults(); Files.writeString(f.toPath(), GSON.toJson(c)); return c;
            } catch (Exception e) { log.warning("config load failed (" + e.getMessage() + ") â€” defaults"); Config c = new Config(); c.defaults(); return c; }
        }
        void defaults() {
            if (currency.values.isEmpty()) {
                String[][] d = {{"GOLD_INGOT","1.0"},{"GOLD_NUGGET","0.1111"},{"GOLD_BLOCK","9.0"},{"RAW_GOLD","1.0"},{"RAW_GOLD_BLOCK","9.0"},
                        {"GOLD_ORE","1.0"},{"DEEPSLATE_GOLD_ORE","1.0"},{"NETHER_GOLD_ORE","1.0"},{"IRON_INGOT","0.12"},{"RAW_IRON","0.12"},
                        {"IRON_ORE","0.12"},{"DEEPSLATE_IRON_ORE","0.12"},{"DIAMOND","8.0"},{"DIAMOND_BLOCK","72.0"},{"EMERALD","6.0"},
                        {"EMERALD_BLOCK","54.0"},{"NETHERITE_INGOT","120.0"},{"NETHERITE_SCRAP","30.0"},{"ANCIENT_DEBRIS","30.0"}};
                for (String[] p : d) currency.values.put(p[0], Double.parseDouble(p[1]));
            }
        }
        void validate() {
            if (alertAllowedDims == null) alertAllowedDims = new ArrayList<>();
            if (security == null) security = new Security();
            if (currency == null) currency = new Currency();
            if (dupe == null) dupe = new Dupe();
            if (perf == null) perf = new Perf();
            if (security.adminUuids == null) security.adminUuids = new ArrayList<>();
            if (currency.values == null) currency.values = new LinkedHashMap<>();
            defaults();
            maxLogFileMB = Math.max(1, maxLogFileMB); logRetentionCount = Math.max(1, logRetentionCount);
            coordIntervalSeconds = Math.max(5, coordIntervalSeconds); liveFlushIntervalSeconds = Math.max(1, liveFlushIntervalSeconds);
            liveHistoryCap = Math.max(50, liveHistoryCap); sessionPersistIntervalSeconds = Math.max(30, sessionPersistIntervalSeconds);
            ioQueueCapacity = Math.max(100, ioQueueCapacity); maxOpenLiveFiles = Math.max(8, maxOpenLiveFiles);
            dumpTailBytes = Math.max(8192, dumpTailBytes); commandChunkChars = Math.max(200, commandChunkChars);
            scanChunksPerTick = Math.max(1, Math.min(16, scanChunksPerTick)); scanMaxRadius = Math.max(8, Math.min(96, scanMaxRadius));
            currency.hopperFlushSeconds = Math.max(2, currency.hopperFlushSeconds);
            currency.hopperAggCap = Math.max(256, currency.hopperAggCap);
            currency.flowLedgerCap = Math.max(256, currency.flowLedgerCap);
            currency.reportIntervalMinutes = Math.max(1, currency.reportIntervalMinutes);
            dupe.ledgerCap = Math.max(128, dupe.ledgerCap);
            dupe.mergeStormCount = Math.max(2, dupe.mergeStormCount);
            dupe.spawnDuplicateCount = Math.max(2, dupe.spawnDuplicateCount);
            movementWindow = Math.max(4, movementWindow); farmMinActions = Math.max(4, farmMinActions);
            detectorCooldownSeconds = Math.max(0, detectorCooldownSeconds);
            security.queryRateLimitPerMinute = Math.max(10, security.queryRateLimitPerMinute);
            perf.tpsFloor = Math.max(5, Math.min(20, perf.tpsFloor));
            perf.degradeMultiplier = Math.max(1, perf.degradeMultiplier);
        }
    }
    private static final class LogManager {
        static final String IPS = "ips.log", LOCATIONS = "locations.log", ACTIVITY = "activity.log", SESSIONS = "sessions.log",
                CHAT = "chat.log", DEATHS = "deaths.log", LOGIN = "login.log", LOGOUT = "logout.log", DEATHLOCS = "deathlocs.log",
                ALERTS = "alerts.log", BANS = "bans.log", COMMANDS = "commands.log", CONNECTIONS = "connections.log",
                XRAY = "xray.log", COMBAT = "combat.log", MOVEMENT = "movement.log", INVENTORY = "inventory.log",
                DUPING = "duping.log", FARMS = "farms.log", SPAWNPOINTS = "spawnpoints.log", VEINS = "veins.log",
                INFRA = "infrastructure.log", ALTS = "alts.log", DETECTIONS = "detections.log",
                CURRENCY = "currency.log", ECONOMY = "economy.log", SECURITY = "security.log", AUDIT = "audit.log", PERFORMANCE = "performance.log";
        static final String[] ALL = {IPS, LOCATIONS, ACTIVITY, SESSIONS, CHAT, DEATHS, LOGIN, LOGOUT, DEATHLOCS, ALERTS, BANS,
                COMMANDS, CONNECTIONS, XRAY, COMBAT, MOVEMENT, INVENTORY, DUPING, FARMS, SPAWNPOINTS, VEINS, INFRA, ALTS,
                DETECTIONS, CURRENCY, ECONOMY, SECURITY, AUDIT, PERFORMANCE};
        static final String[] KEYS = {"ips","locations","activity","sessions","chat","deaths","login","logout","deathlocs","alerts",
                "bans","commands","connections","xray","combat","movement","inventory","duping","farms","spawnpoints","veins",
                "infrastructure","alts","detections","currency","economy","security","audit","performance"};
        static final Set<String> CHAINED = Set.of(CURRENCY, DUPING, SECURITY, AUDIT, BANS, DETECTIONS, ECONOMY);
        static String fileFor(String k) {
            return switch (k.toLowerCase(Locale.ROOT)) {
                case "ips" -> IPS; case "locations", "locs" -> LOCATIONS; case "activity" -> ACTIVITY; case "sessions" -> SESSIONS;
                case "chat" -> CHAT; case "deaths" -> DEATHS; case "login" -> LOGIN; case "logout" -> LOGOUT; case "deathlocs" -> DEATHLOCS;
                case "alerts" -> ALERTS; case "bans" -> BANS; case "commands" -> COMMANDS; case "connections" -> CONNECTIONS;
                case "xray" -> XRAY; case "combat" -> COMBAT; case "movement" -> MOVEMENT; case "inventory" -> INVENTORY;
                case "duping", "dupes" -> DUPING; case "farms" -> FARMS; case "spawnpoints", "spawns" -> SPAWNPOINTS;
                case "veins" -> VEINS; case "infrastructure", "infra" -> INFRA; case "alts" -> ALTS; case "detections" -> DETECTIONS;
                case "currency" -> CURRENCY; case "economy" -> ECONOMY; case "security" -> SECURITY; case "audit" -> AUDIT;
                case "performance", "perf" -> PERFORMANCE; default -> null;
            };
        }
        private final Panopticon plugin; Config cfg;
        private volatile Path logDir, liveDir;
        private final ReentrantLock wlock = new ReentrantLock(), llock = new ReentrantLock();
        private final Map<String, BufferedWriter> writers = new HashMap<>();
        private final Map<String, Long> bytes = new HashMap<>();
        private final Map<String, String> chain = new HashMap<>();
        private final LinkedHashMap<String, LiveChannels> liveChannels = new LinkedHashMap<>(16, 0.75f, true);
        LogManager(Panopticon p, Config c) { plugin = p; cfg = c; }
        void init() {
            logDir = plugin.getDataFolder().toPath().resolve(cfg.logDir).toAbsolutePath();
            liveDir = plugin.getDataFolder().toPath().resolve(cfg.liveDir).toAbsolutePath();
            try { Files.createDirectories(logDir); Files.createDirectories(liveDir); } catch (IOException e) { plugin.getLogger().warning("dirs: " + e.getMessage()); }
        }
        Path logDir() { return logDir; } Path liveDir() { return liveDir; }
        String header(String file) {
            String title = file.replace(".log", "").toUpperCase(Locale.ROOT);
            return "â•".repeat(104) + System.lineSeparator()
                    + " PANOPTICON Â· GrayCore Technology Â· " + title + System.lineSeparator()
                    + " version " + VERSION + " Â· opened " + Instant.now() + " Â· UTF-8 plain text Â· Notepad-safe" + System.lineSeparator()
                    + " format: [timestamp UTC] [CHANNEL] [LEVEL] subject â”‚ detail" + (CHAINED.contains(file) ? "   âŸ¨hashâŸ© = tamper-evident chain" : "") + System.lineSeparator()
                    + "â•".repeat(104);
        }
        void ensureExists(String f, String h) {
            if (logDir == null) init();
            Path p = logDir.resolve(f);
            try { if (!Files.exists(p)) Files.writeString(p, h + System.lineSeparator(), StandardCharsets.UTF_8, StandardOpenOption.CREATE); }
            catch (IOException e) { plugin.getLogger().severe("cannot create " + p + ": " + e.getMessage()); }
        }
        void append(String f, String content) { plugin.submitIo(() -> write(f, content)); }
        private void write(String f, String content) {
            if (logDir == null) init();
            wlock.lock();
            try {
                BufferedWriter w = writers.get(f);
                if (w == null) { w = Files.newBufferedWriter(logDir.resolve(f), StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.APPEND); writers.put(f, w); }
                String out = content;
                if (cfg.logIntegrity && CHAINED.contains(f)) {
                    String prev = chain.getOrDefault(f, "GENESIS");
                    String h = sha(prev + content).substring(0, 8);
                    chain.put(f, h);
                    out = content + " âŸ¨" + h + "âŸ©";
                }
                w.write(out); w.write(System.lineSeparator());
                bytes.merge(f, (long) out.length() + 2, Long::sum);
            } catch (IOException e) { plugin.dropped.incrementAndGet(); plugin.getLogger().warning("write " + f + ": " + e.getMessage()); }
            finally { wlock.unlock(); }
        }
        void flushWriters() { wlock.lock(); try { for (BufferedWriter w : writers.values()) try { w.flush(); } catch (IOException ignored) {} } finally { wlock.unlock(); } }
        void rotateIfNeeded() {
            if (cfg.maxLogFileMB <= 0) return;
            long cap = (long) cfg.maxLogFileMB * 1024 * 1024;
            wlock.lock();
            try {
                for (String f : new ArrayList<>(writers.keySet())) {
                    if (bytes.getOrDefault(f, 0L) <= cap) continue;
                    try { writers.get(f).flush(); writers.get(f).close(); } catch (IOException ignored) {}
                    writers.remove(f); bytes.remove(f); chain.remove(f);
                    Path src = logDir.resolve(f), dst = src.resolveSibling(f + "." + System.currentTimeMillis());
                    try { Files.move(src, dst); prune(f); } catch (IOException ignored) {}
                }
            } finally { wlock.unlock(); }
        }
        private void prune(String base) {
            try (var ds = Files.newDirectoryStream(logDir, base + ".*")) {
                List<Path> rot = new ArrayList<>(); for (Path p : ds) rot.add(p);
                rot.sort(Comparator.comparing(Path::getFileName));
                int excess = rot.size() - cfg.logRetentionCount;
                for (int i = 0; i < excess; i++) try { Files.deleteIfExists(rot.get(i)); } catch (IOException ignored) {}
            } catch (IOException ignored) {}
        }
        List<String> tail(String f, int maxLines, int maxBytes) {
            if (logDir == null) init();
            Path p = logDir.resolve(f); if (!Files.exists(p)) return List.of();
            List<String> out = new ArrayList<>();
            try (RandomAccessFile raf = new RandomAccessFile(p.toFile(), "r")) {
                long len = raf.length(), start = Math.max(0, len - maxBytes);
                raf.seek(start);
                byte[] buf = new byte[(int) (len - start)]; raf.readFully(buf);
                String[] lines = new String(buf, StandardCharsets.UTF_8).split("\\R");
                int from = start > 0 ? 1 : 0;
                for (int i = Math.max(from, lines.length - maxLines); i < lines.length; i++) out.add(lines[i]);
            } catch (IOException e) { plugin.getLogger().warning("tail: " + e.getMessage()); }
            return out;
        }
        List<String> searchStream(String f, String q, int cap, int maxBytes) {
            if (logDir == null) init();
            Path p = logDir.resolve(f); if (!Files.exists(p) || cap <= 0) return List.of();
            List<String> out = new ArrayList<>(); long budget = maxBytes;
            try (BufferedReader br = Files.newBufferedReader(p, StandardCharsets.UTF_8)) {
                String line;
                while ((line = br.readLine()) != null && out.size() < cap && budget > 0) { budget -= line.length() + 1; if (line.toLowerCase(Locale.ROOT).contains(q)) out.add(line); }
            } catch (IOException e) { plugin.getLogger().warning("search: " + e.getMessage()); }
            return out;
        }
        void liveAppend(String uuid, String pos, String ev) {
            if (liveDir == null) init();
            llock.lock();
            try { LiveChannels ch = channels(uuid); if (pos != null) full(ch.pos, pos); if (ev != null) full(ch.ev, ev); evict(); }
            catch (IOException e) { plugin.getLogger().warning("live " + uuid + ": " + e.getMessage()); }
            finally { llock.unlock(); }
        }
        void liveMeta(String uuid, String json) {
            if (liveDir == null) init();
            try { Path dir = liveDir.resolve(uuid); Files.createDirectories(dir); Files.writeString(dir.resolve("meta.log"), json, StandardCharsets.UTF_8, StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING); }
            catch (IOException e) { plugin.getLogger().warning("meta: " + e.getMessage()); }
        }
        private LiveChannels channels(String uuid) throws IOException {
            LiveChannels ch = liveChannels.get(uuid);
            if (ch == null) {
                Path dir = liveDir.resolve(uuid); Files.createDirectories(dir);
                ch = new LiveChannels(
                        FileChannel.open(dir.resolve("positions.log"), StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.APPEND),
                        FileChannel.open(dir.resolve("events.log"), StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.APPEND));
                liveChannels.put(uuid, ch);
            }
            return ch;
        }
        private void evict() { while (liveChannels.size() > Math.max(8, cfg.maxOpenLiveFiles)) { var it = liveChannels.entrySet().iterator(); if (!it.hasNext()) break; var e = it.next(); it.remove(); e.getValue().close(); } }
        void closeLive(String uuid) { llock.lock(); try { LiveChannels c = liveChannels.remove(uuid); if (c != null) c.close(); } finally { llock.unlock(); } }
        private static void full(FileChannel ch, String s) throws IOException { ByteBuffer b = ByteBuffer.wrap(s.getBytes(StandardCharsets.UTF_8)); while (b.hasRemaining()) ch.write(b); }
        void closeAll() {
            wlock.lock(); try { for (BufferedWriter w : writers.values()) try { w.flush(); w.close(); } catch (IOException ignored) {} writers.clear(); bytes.clear(); } finally { wlock.unlock(); }
            llock.lock(); try { for (LiveChannels c : liveChannels.values()) c.close(); liveChannels.clear(); } finally { llock.unlock(); }
        }
        private static final class LiveChannels {
            final FileChannel pos, ev;
            LiveChannels(FileChannel p, FileChannel e) { pos = p; ev = e; }
            void close() { try { pos.close(); } catch (IOException ignored) {} try { ev.close(); } catch (IOException ignored) {} }
        }
    }
}