.PHONY: build
build:
	$(MAKE) -C native build
	cargo build

.PHONY: check
check: build
	nix fmt -- --ci
	cargo clippy --all-targets -- -D warnings
	lake -d lean build --wfail
	LEANKEEL_ADAPTER="$$(pwd)/native/.lake/build/bin/leankeel-adapter" \
		"$${CARGO_TARGET_DIR:-target}/debug/leankeel" --output text source check-source \
		--config lean/leankeel.toml --paths lean
	git diff --exit-code -- .leanfran lean
	test -z "$$(git ls-files --others --exclude-standard -- .leanfran lean)"
	LEANKEEL_ADAPTER="$$(pwd)/native/.lake/build/bin/leankeel-adapter" cargo test

.PHONY: audit
audit:
	lake -d audit build --wfail

.PHONY: format
format:
	nix fmt
