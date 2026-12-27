.PHONY: build
build:
	$(MAKE) -C native build
	cargo build

.PHONY: check
check: build
	LEANKEEL_ADAPTER="$$(pwd)/native/.lake/build/bin/leankeel-adapter" \
		$(MAKE) check-source LEANKEEL="$${CARGO_TARGET_DIR:-target}/debug/leankeel"
	LEANKEEL_ADAPTER="$$(pwd)/native/.lake/build/bin/leankeel-adapter" cargo test

.PHONY: check-source
check-source:
	nix fmt -- --ci
	cargo clippy --all-targets -- -D warnings
	leanfran --lang rust check --require proved
	diff -r lean/LeanRustGen/Embed .leanfran/rust/workspace/LeanRustGen/Embed
	lake -d lean build --wfail
	"$(LEANKEEL)" --output text source check-source \
		--config lean/leankeel.toml --paths lean
	git diff --exit-code -- .leanfran lean leanfran.manifest.json leanfran.lock
	test -z "$$(git ls-files --others --exclude-standard -- .leanfran lean leanfran.manifest.json leanfran.lock)"

.PHONY: generate
generate:
	leanfran --lang rust check --require proved
	rm -rf lean/LeanRustGen/Embed
	cp -R .leanfran/rust/workspace/LeanRustGen/Embed lean/LeanRustGen/Embed

.PHONY: audit
audit:
	lake -d audit build --wfail

.PHONY: format
format:
	nix fmt
