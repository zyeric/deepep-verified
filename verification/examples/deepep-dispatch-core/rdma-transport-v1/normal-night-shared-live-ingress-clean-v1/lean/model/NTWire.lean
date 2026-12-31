import NTWireIff

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "quiet0" => mixedQuiet u fit h done p
local notation "num0" => mixedSerial u fit h done p

theorem windowUnique {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {r : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read) :
    (∀ T, (Windowed u fit h done p H) T → T.readsFrom r=((WireBridge.run md0 p H Y)).readsFrom r ∧ T.readValue r=((WireBridge.run md0 p H Y)).readValue r) ↔
      (quiet0 r → ∀ w, ¬ ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 r w) := by
  constructor
  · intro all qr w early
    obtain ⟨T,ok,_,_,_,_,_,ne,_⟩ := windowInstall u fit h done fixed0 g rd qr early
    exact ne (all T ok).1
  intro exclude T ok
  have same := ((windowIff u fit h done fixed0 g rd (T.readsFrom r)).mp ⟨T,ok,rfl⟩).resolve_right
    (fun hit => exclude hit.1 _ hit.2)
  have rd0 := (_root_.W2.Mask.rd.mp rd).2
  exact ⟨same,(ok.1.ok.valueAgreement rd0).trans ((congrArg ((WireBridge.code md0 p H)).writeValue same).trans
    ((canonicalExecution fixed0 g).full.valueAgreement rd0).symm)⟩

#assert_proof_axioms windowUnique
#print axioms windowUnique

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
