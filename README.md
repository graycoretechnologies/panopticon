# panopticon
Panopticon by Graycore is a surveillance-forensics platform for Minecraft server admins.
- Requires Java 21.

- features:
   Player sessions, coordinates, IP history, inventory state, chat, commands, deaths, and combat activity
- Gold-standard economic tracking for items, containers, hoppers, trades, drops, pickups, and nested shulker boxes
- Dupe and economy detectors for conservation failures, mirrored transfers, item clones, merge storms, duplicate spawns, and supply drift
- X-ray, reach, combat-log, movement, AFK farm, alt-account, and grief-related detection
- Ore-vein, infrastructure, container, and nearby block scans
- Live event trails, searchable structured logs, hash-chained sensitive logs, and JSON session/export data
- TPS-aware performance throttling
- Runtime lockdown and configurable administrator allowlist

- Panopticon commands require `panopticon.admin`, and tab completion is provided.

```text
/panopticon help
/panopticon status
/panopticon debug
/panopticon perf
/panopticon reload
/panopticon lockdown on|off
```

### Player and identity

```text
/panopticon report <player>
/panopticon inventory <player> [full|history]
/panopticon hotbar <player>
/panopticon ender <player>
/panopticon health <player>
/panopticon effects <player>
/panopticon session <player>
/panopticon whois <player>
/panopticon ip <player>
/panopticon ips
/panopticon alts <player>
/panopticon spawnpoint <player>
/panopticon spawns <player>
```

### Economy and detection

```text
/panopticon currency <player>
/panopticon wealth <player>
/panopticon flows <player>
/panopticon economy
/panopticon richest
/panopticon stashes
/panopticon supply
/panopticon clones
/panopticon dupes [lines]
/panopticon xray <player>
/panopticon combat <player>
/panopticon movement <player>
/panopticon farms <player>
/panopticon anomalies <player>
/panopticon detections [player]
```

### World and forensics

```text
/panopticon coords
/panopticon near
/panopticon containers <player>
/panopticon containerinfo
/panopticon find <player> <block>
/panopticon veins <player|x z> [radius]
/panopticon infra <player> [radius]
/panopticon scanstatus
/panopticon live <player|list>
/panopticon events <player>
/panopticon recent
/panopticon alerts
/panopticon commands <player>
/panopticon connections
/panopticon search <query> [file]
/panopticon dump <file>
/panopticon top <metric>
/panopticon export <player>
```

### Security

```text
/panopticon audit [lines]
/panopticon security [lines]
/panopticon watchers
/panopticon watch <player>
/panopticon ban
/panopticon unban <player>
/panopticon purge
/panopticon clear
```

## Logs

The plugin writes plain-text logs to `panopticon-logs`, including:

- `activity.log`
- `alerts.log`
- `chat.log`
- `commands.log`
- `connections.log`
- `detections.log`
- `duping.log`
- `economy.log`
- `currency.log`
- `inventory.log`
- `locations.log`
- `security.log`
- `sessions.log`
- `xray.log`

Sensitive detection logs can use a hash chain when `logIntegrity` is enabled.
