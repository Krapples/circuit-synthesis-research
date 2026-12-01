# Install: Luna + Sol for SynSat (Codex)

1. Extract the ZIP into the `circuit-synthesis-research` root, preserving hidden
   `.codex` paths. If any included file already exists, review differences rather
   than blindly overwriting it. This package does not replace AGENTS.md, dispatcher
   files, or your existing .codex/config.toml.
2. Start a new Codex conversation in that repository. Select GPT-6 Luna (Medium,
   or High if preferred) in the model picker. The custom Sol definition is project
   scoped. Trust the project if prompted. If using config rather than the picker,
   merge `.codex/luna-config.example.toml` into `.codex/config.toml` (do not duplicate
   existing TOML tables). Model availability depends on your Codex installation.
3. Paste the contents of `LUNA_START.txt`. Luna owns the loop and invokes Sol itself.
   No second user conversation or manual context transfer is needed.

Native Codex agents share some runtime configuration. The included Sol definition
reduces features and forbids tool use, but cannot enforce a completely tool-free
sandbox if the parent exposes inherited tools. See LUNA_WORKFLOW.md for a preflight
and optional strict tool-free Responses API bridge. Strict mode requires a separate
API key and may incur separate charges; it is never automatically enabled.

Designed for synsat-pnp-dispatcher, with or without the handoff PR merged. With PR #4,
use handoff.json as a routing index. Without it, Luna can still use target/result JSON
and its briefing contract. The archive makes no changes to Git or the live desk.

References: https://developers.openai.com/codex/subagents and
https://developers.openai.com/codex/config-reference. Native agent availability and
actual exposed tools need checking in your installed Codex version.
