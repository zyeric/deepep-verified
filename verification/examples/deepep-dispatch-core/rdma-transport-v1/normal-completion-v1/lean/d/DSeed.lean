import DWrap
import DLayoutChecks

/-! Share launch and inputs only. The joint observer is parametrized by
the actual graph and never imports the preliminary ideal-cell customer. -/
namespace Q1.Progress.Output.Dispatch.Wrap
abbrev input := DLayout.seed B
abbrev bytes (d : D) := input.bytes d
end Q1.Progress.Output.Dispatch.Wrap
