#!/usr/bin/env bash
# A PreToolUse hook on Bash (.claude/settings.json): before a command that
# runs a timed step, `scripts/timed [--at-least N] NAME …`, say how long it
# is expected to take, from `scripts/timed --expect NAME`, to the user
# (systemMessage) and to Claude (additionalContext), whether the command
# runs in the foreground or the background: a background command's output
# goes to a file, so the wrapper's own first line reaches neither then.
# Kayak's `.claude/hooks/expect-time.sh`, its steps that time themselves
# aside (fixpt has none: every step is timed by name). Never blocks: any
# trouble here, and the command runs as it would have.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
cmd=$(jq -r '.tool_input.command // ""' 2>/dev/null) || exit 0
[ -n "$cmd" ] || exit 0

names=()
add() { case " ${names[*]-} " in *" $1 "*) ;; *) names+=("$1") ;; esac; }

# `scripts/timed [--at-least N] NAME …`, not `--expect` (already asked).
rest=$cmd
while [[ $rest =~ scripts/timed[[:space:]]+(--at-least[[:space:]]+[0-9]+[[:space:]]+)?([A-Za-z0-9_.-]+)(.*) ]]; do
    n=${BASH_REMATCH[2]} rest=${BASH_REMATCH[3]}
    [ "$n" = "--expect" ] || add "$n"
done

[ "${#names[@]}" -gt 0 ] || exit 0
lines=""
for n in "${names[@]}"; do
    l=$("$root/scripts/timed" --expect "$n" 2>/dev/null | head -1)
    # `--expect` says when it "started"; nothing has, so say none of it.
    l=${l%%; started*}
    [ -n "$l" ] && lines+="$l"$'\n'
done
[ -n "$lines" ] || exit 0
lines=${lines%$'\n'}
jq -n --arg m "$lines" '{
  systemMessage: $m,
  hookSpecificOutput: {
    hookEventName: "PreToolUse",
    additionalContext: ("Expected times of the steps this command runs (scripts/timed): " + $m + ". Say them to the user in your message now, before or as you start this; a step with no runs recorded may be misnamed.")
  }
}'
