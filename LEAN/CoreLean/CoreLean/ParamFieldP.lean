module

public import CoreLean.WalkProductI
public import CoreLean.ParamFieldA
public import CoreLean.ParamFieldO

@[expose] public section

/-!
# `prop:parameter-field`(vi): the operators with parameters are conjugated

At a quadruple `Φ` and at its transform `Φ^u` under a complex gauge transformation, both admissible on `Y`, the terms of
a family of walk terms whose parameter does not vanish are conjugated by (W2), and so is their sum
(`opParam_gauge`, the action being a continuous linear equivalence). For the canonical triple this gives
`H(s)(Φ^u)(Ad_uν) = Ad_u H(s)(Φ)ν`, the same for `H₀(s)`, and `G̃(s)(Φ^u)(Ad_u g) = Ad_u G̃(s)(Φ)g`
(`paramTripleOps_gauge`): the first step of the proof of `prop:parameter-field`(vi).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The operator with parameters of a family of walk terms is covariant** under a complex gauge transformation which
maps a quadruple admissible on `Y` to one admissible on `Y`, when the parameter vanishes at the walks not in `Y`
(W2, summed with the action as a continuous linear equivalence). -/
theorem opParam_gauge {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hF : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (e : E₂ ≃L[ℂ] E₂) (he : ∀ f, κ₂.act u f = e f)
    (m n : ℕ) (Yc : Set Torus) (s : Torus → ℂ) {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u))
    (hs : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ Y) (f : E₁) :
    opParam m n Yc ω K s (Φ.gauge u) (κ₁.act u f) = e (opParam m n Yc ω K s Φ f) := by
  unfold opParam
  rw [e.map_tsum]
  congr 1
  funext ι
  by_cases hw : walkParam m n Yc s (ω ι) = 0
  · rw [hw, zero_smul, zero_smul, map_zero]
  · rw [map_smul, hF.covariant ι Φ u hu (hΦ.mono (hs ι hw)) (hΦu.mono (hs ι hw)) f, he]

/-- `Ad_u` on `1`-forms as a continuous linear equivalence is the action of `fieldKind1`. -/
theorem fieldKind1_act_eq (β : ℝ) (u : Site (SequenceAverages.N0 S) → GLN) (f : F1) :
    (fieldKind1 (N := N) (S := S) β).act u f = RelativeAverage.adFEquiv u f := rfl

/-- **The values of the canonical triple** where a triple with the values of the operators with parameters exists. -/
theorem paramTripleOps_spec {G : GaugeGroup N} {hG : G.LieInput} {Zs : Set Torus} {m n : ℕ} {Yc : Set Torus}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {s : Torus → ℂ} {Φ : Quad S N}
    (h : ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val))) :
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ
    (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) := by
  intro op
  have e : op = h.choose := by
    show paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ = _
    unfold paramTripleOps
    rw [dif_pos h]
  rw [e]
  exact h.choose_spec

/-- The adjoint action on the rows, at the initial points of the bonds. -/
def rowAd (Z : Set Torus) (u : Site (SequenceAverages.N0 S) → GLN) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetRows (S := S) Z → Mat :=
  fun c => Ad (u (BlockFormDirichlet.LayerBump.initialFine S c.val)) (ν c)

omit [NeZero N] in
theorem extRows_rowAd (Z : Set Torus) (u : Site (SequenceAverages.N0 S) → GLN)
    (ν : retainedTripleSetRows (S := S) Z → Mat) :
    extRows Z (rowAd Z u ν) = (dataKind (N := N) S).act u (extRows Z ν) := by
  funext c
  show extRows Z (rowAd Z u ν) c = Ad (u (BlockFormDirichlet.LayerBump.initialFine S c)) (extRows Z ν c)
  unfold extRows
  split_ifs with h
  · rfl
  · simp only [Ad, Matrix.mul_zero, Matrix.zero_mul]

/-- **The canonical triple is conjugated** (`prop:parameter-field`(vi), first step): at a quadruple admissible on `Y`
whose transform is admissible on `Y`, with parameters vanishing at the walks not in `Y`, and where the two triples with
the values of the operators with parameters exist. -/
theorem paramTripleOps_gauge {G : GaugeGroup N} {hG : G.LieInput} {Zs : Set Torus} {m n : ℕ} {Yc : Set Torus}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {β B δ : ℝ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → Src →L[ℂ] F1}
    (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ωH bH KH)
    (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ω0 b0 K0)
    (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 B 1 δ ωT bT KT)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified) {s : Torus → ℂ}
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u))
    (hsH : ∀ ι, walkParam m n Yc s (ωH ι) ≠ 0 → (ωH ι).X ⊆ Y)
    (hs0 : ∀ ι, walkParam m n Yc s (ω0 ι) ≠ 0 → (ω0 ι).X ⊆ Y)
    (hsT : ∀ ι, walkParam m n Yc s (ωT ι) ≠ 0 → (ωT ι).X ⊆ Y)
    (hex : ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)))
    (hex' : ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s (Φ.gauge u) (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s (Φ.gauge u) (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s (Φ.gauge u) (0, 0, g.val))) :
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ
    let op' := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s (Φ.gauge u)
    (∀ ν, (op'.H (rowAd Zs u ν)).val = AdF1 u (op.H ν).val) ∧
      (∀ ν, (op'.H₀ (rowAd Zs u ν)).val = AdF1 u (op.H₀ ν).val) ∧
      (∀ g g' : retainedTripleFineSpace hG Zs, g'.val = AdF1 u g.val →
        (op'.green g').val = AdF1 u (op.green g).val) := by
  intro op op'
  obtain ⟨hH, hH₀, hg⟩ := paramTripleOps_spec hex
  obtain ⟨hH', hH₀', hg'⟩ := paramTripleOps_spec hex'
  refine ⟨fun ν => ?_, fun ν => ?_, fun g g' hgg => ?_⟩
  · rw [hH', hH, extRows_rowAd]
    exact opParam_gauge hHf hu (RelativeAverage.adFEquiv u) (fun f => rfl) m n Yc s hΦ hΦu hsH _
  · rw [hH₀', hH₀, extRows_rowAd]
    exact opParam_gauge h0f hu (RelativeAverage.adFEquiv u) (fun f => rfl) m n Yc s hΦ hΦu hs0 _
  · rw [hg', hg, hgg]
    have hact : ((0 : Form2 N (SequenceAverages.N0 S)), (0 : Form0 N (SequenceAverages.N0 S)), AdF1 u g.val) =
        (divKind (N := N) (S := S) β).act u (0, 0, g.val) := by
      show _ = ((fun μ ν x => Ad (u x) ((0 : Form2 N (SequenceAverages.N0 S)) μ ν x)),
        (fun x => Ad (u x) ((0 : Form0 N (SequenceAverages.N0 S)) x)), fun μ x => Ad (u x) (g.val μ x))
      simp only [Pi.zero_apply, Ad, Matrix.mul_zero, Matrix.zero_mul]
      rfl
    rw [hact]
    exact opParam_gauge hTf hu (RelativeAverage.adFEquiv u) (fun f => rfl) m n Yc s hΦ hΦu hsT _

end WalkFamilies
end CoreLean
