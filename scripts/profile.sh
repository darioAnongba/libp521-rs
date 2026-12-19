# Source from a check script after resolving $ref. Match a complete
# upstream revision, including both Lean models and the Go implementation.
case "$(git -C "$ref" rev-parse HEAD)" in
    e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14)
        draft=v4; expanded=packed66; final=packed66; fixtures=tests/vectors ;;
    53f98476a83cc1d8c08920dbde0baa3b359eefb0)
        draft=v5; expanded=short256; final=compact131; fixtures=tests/vectors/v5 ;;
    a19d6d29309f57b46885c9ead8d6605faef9c403)
        draft=v6; expanded=masked521; final=masked521/compact131; fixtures=tests/vectors/v6 ;;
    *) echo 'Unknown libp521 revision. See CONTRIBUTING.md for pins.' >&2; exit 1 ;;
esac
test -z "$(git -C "$ref" status --porcelain --untracked-files=all)"
echo "Checking libp521/$draft"
