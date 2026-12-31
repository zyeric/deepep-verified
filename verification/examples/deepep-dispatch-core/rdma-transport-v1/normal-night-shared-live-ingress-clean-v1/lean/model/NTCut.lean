import NTNoGap

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "ch0" => channels u h done fit
local notation "ev0" => IngressLabel.event u fit h done
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "num0" => mixedSerial u fit h done p
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

def AtWindow (q : Posting v) (F : Checks q → (md0).source.g.E)
    (k : Nat) (U : Execution (Carrier md0 q ⊕ Pulse.Node) Nat) : Prop :=
  let slices := WireBridge.slice md0 q
  let P := cutP (WireBridge.code md0 q F) (slices k)
  Consistent P U ∧ ByteTighten.Links P (mixedQuiet u fit h done q)
    (mixedSerial u fit h done q) slices U ∧ WireBridge.Observed v n k U ∧
    Enforces u fit h done q F k (Fuse.dataPart U)

theorem restrictWindow {H : Checks p → (md0).source.g.E}
    {T : Execution E0 Nat} (win : Windowed u fit h done p H T)
    (k : Nat) : AtWindow u fit h done p H k (cutY T (cal0 k)) :=
  ⟨win.1.cuts k,ByteTighten.linksAtCut win.1.links k,(win.2 k).1,(win.2 k).2.1⟩

theorem cutWriteRecovery {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {U : Execution E0 Nat}
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U)
    (links : ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 U) :
    ∀ a w, q0 w → (U.coherence a w ↔ (cutY (WireBridge.run md0 p H Y) (cal0 k)).coherence a w) := by
  have d := ByteTighten.masked (mixedData u fit h done fixed0 g) ((canonicalExecution fixed0 g).cuts k)
  apply (ByteTighten.gapsIff d ok links).mp
  intro a w next late noInit
  obtain ⟨qw,wa,ww,addr,lt⟩ := next.1
  obtain ⟨la,wr⟩ := _root_.W2.Mask.wr.mp wa
  obtain ⟨ia,notw⟩ := (writeCalendar u fit h done fixed0 g a w
    ⟨qw,wr,(_root_.W2.Mask.wr.mp ww).2,addr,lt⟩).resolve_left late
  exact False.elim (noInit ⟨⟨la,ia⟩,fun hit => notw hit.2⟩)

theorem earlierOrEqual (fixed0 : OnGraph md0) {a w : E0} (qa : q0 a) (qw : q0 w)
    (late : ¬ByteTighten.compatible cal0 a w) :
    ByteTighten.compatible cal0 w a := by
  obtain ⟨d,c,s,m,rfl⟩ := quietSite u fit h done (p:=p) a qa
  obtain ⟨d',c',s',m',rfl⟩ := quietSite u fit h done (p:=p) w qw
  intro t atA
  refine Classical.byContradiction ?_
  intro noW
  apply late
  intro j atW
  rcases Nat.le_total t j with up|down
  · exact Join.grows fixed0 (p:=p) up (.inl (ev0 d c s m)) atA
  exact False.elim (noW (Join.grows fixed0 (p:=p) down (.inl (ev0 d' c' s' m')) atW))

/-- At one cut, any consistent candidate implementing the compatible
    links has just the same choice set at an unnamed active read. No
    past assumption on this candidate and no projected control values. -/
theorem cutAlternatives {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {U : Execution E0 Nat}
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U)
    (links : ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 U)
    {r : E0} (qr : q0 r) (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read) :
    U.readsFrom r=((WireBridge.run md0 p H Y)).readsFrom r ∨ ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 r (U.readsFrom r) := by
  have full := mixedData u fit h done fixed0 g
  have cuts := (canonicalExecution fixed0 g).cuts
  have d := ByteTighten.masked full (cuts k)
  have req := (ByteTighten.linksIff ok).mp links
  obtain ⟨live,rd0⟩ := _root_.W2.Mask.rd.mp rd
  have atR := d.ok.rfSameAddress rd
  have after := req _ _ ((ByteTighten.timeAtCut k).mpr
    ⟨live,(ByteTighten.timeAtQuiet full qr).mp (ByteTighten.retainRead full cuts qr rd0)⟩)
  have wr := ok.rfIsWrite rd
  have addr := ok.rfSameAddress rd
  by_cases eq : U.readsFrom r=((WireBridge.run md0 p H Y)).readsFrom r
  · exact .inl eq
  rcases d.ok.coherenceTotal wr (d.ok.rfIsWrite rd) (addr.trans atR.symm) eq with older|later
  · have old := cutWriteRecovery u fit h done fixed0 g ok links (U.readsFrom r)
      ((WireBridge.run md0 p H Y).readsFrom r) ((d.closed _ _ atR).mpr qr)
    exact False.elim (ok.noOlderSource rd after (old.mpr older))
  have qw := (d.closed _ _ addr).mpr qr
  have lt := ((d.co _ _ qw).mp later).2.2.2
  rw [d.rf _ qr rd] at lt
  have late : ¬ ByteTighten.compatible cal0 r (U.readsFrom r) := fun cmp =>
    ok.noFutureSource rd (req _ _ ⟨ByteTighten.commLocal d qw (.fromRead rd later),cmp⟩) rfl
  exact .inr ⟨(_root_.W2.Mask.wr.mp wr).2,addr,lt,
    earlierOrEqual u fit h done fixed0 qr qw late,late⟩

/-- Pointwise extension of one RF and its value. This does not extend
    the entire cut candidate or its unobserved extra causes. -/
theorem oneReadExtends {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {r : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read)
    (w : E0) (value : Nat) :
    (∃ U, AtWindow u fit h done p H k U ∧ U.readsFrom r=w ∧ U.readValue r=value) ↔
    (∃ T, Windowed u fit h done p H T ∧ T.readsFrom r=w ∧ T.readValue r=value) := by
  constructor
  · rintro ⟨U,ok,rfl,rfl⟩
    obtain ⟨valid,links,obs,enf⟩ := ok
    have one : ∃ T, Windowed u fit h done p H T ∧ T.readsFrom r=U.readsFrom r := by
      apply (windowIff u fit h done fixed0 g rd _).mpr
      by_cases named : Named u fit h done p r
      · exact .inl (Definite.namedRead u fit h done fixed0 g valid enf obs r rd named)
      exact (cutAlternatives u fit h done fixed0 g valid links named rd).imp_right (fun e => ⟨named,e⟩)
    obtain ⟨T,win,same⟩ := one
    exact ⟨T,win,same,(win.1.ok.valueAgreement (_root_.W2.Mask.rd.mp rd).2).trans
      ((congrArg ((WireBridge.code md0 p H)).writeValue same).trans (valid.valueAgreement rd).symm)⟩
  rintro ⟨T,win,rf,rv⟩
  exact ⟨_,restrictWindow u fit h done win k,rf,rv⟩

#assert_proof_axioms restrictWindow
#assert_proof_axioms cutWriteRecovery
#assert_proof_axioms earlierOrEqual
#assert_proof_axioms cutAlternatives
#assert_proof_axioms oneReadExtends
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
