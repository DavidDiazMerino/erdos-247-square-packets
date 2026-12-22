#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
export LEAN_PATH="$tmp:$LEAN_PATH"
mods=(CoreH247 PrefixH247 EnergyH247 RichH247 BoundH247 SieveH247 DensityH247 SquaresH247 MainH247 PacketsH247 WordsH247 StatementH247 MomentI247 ApproxI247 BalanceI247 ResidueI247 CubicI247 ScaleI247 FamilyI247 CodeI247 DensityI247 StatementI247 TestI247 MomentJ247 ApproxJ247 BalanceJ247 RadixJ247 ModJ247 SplitJ247 LocalJ247 TransJ247 FamilyJ247 RichJ247 CodeJ247 DensityJ247 CountJ247 StatementJ247 BoundaryJ247 AvoidJ247 GridJ247 ThinSplitJ247 ThinLocalJ247 ThinTransJ247 Graph247 CoreK247 BlocksF247 Fusion247 RoomK247 StatementK247 All247)
for mod in "${mods[@]}"; do
    echo "Compiling $mod"
    lean -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" | tee "$tmp/report"
    grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$tmp/report"
    if grep 'depends on axioms:' "$tmp/report" | grep -Fv 'depends on axioms: [propext, Classical.choice, Quot.sound]'; then exit 1; fi
    leanchecker -v "$mod"
done
python3 ../tests/negative.py
echo OK
