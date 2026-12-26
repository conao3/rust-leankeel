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
	lake -d lean build --wfail
	"$(LEANKEEL)" --output text source check-source \
		--config lean/leankeel.toml --paths lean
	git diff --exit-code -- .leanfran lean
	test -z "$$(git ls-files --others --exclude-standard -- .leanfran lean)"

.PHONY: audit
audit:
	lake -d audit build --wfail

.PHONY: format
format:
	nix fmt
