module

public import CoreLean.SupW22

@[expose] public section

/-! # The averages on either side of a family of `lem:sup-walks`

BALABAN_CORE.tex, l. 9913–9914: "The same holds, with the constants and the numbers multiplied by `2` for each average,
for these terms followed on the left by `Q'`, as maps into data, or on the right by `Q'^*`, as maps from data, or both, and
they are expansions of the operators formed in the same way". For a family of terms `M_ι` from sources to sources on
walks of radius `0` at their ends, vanishing on the blocks outside `□̃⁴` of the first cube and reading their argument at
the block centres in `□̃⁴` of the last cube, the terms `Lq·M_ι·Rq` (`Lq = Q'` or `1`, `Rq = Q'^*` or `1`) form a family
with the constant and the numbers multiplied by `2^{lQ + rQ}` (`family_Q_all`, from `family_Qsd_right` and
`family_Qd_left`), and an expansion of `M` gives one of `Lq·M·Rq` (`expansion_Q`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

omit [NeZero N] in
/-- A family with equal constants, numbers and terms. -/
lemma IsWalkFamily.cast {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B B' : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b b' : I → ℝ} {K K' : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hB : B = B') (hb : ∀ ι, b ι = b' ι) (hK : ∀ ι Φ, K ι Φ = K' ι Φ) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B' p δ ω b' K' := by
  have hb' : b = b' := funext hb
  have hK' : K = K' := funext fun ι => funext fun Φ => hK ι Φ
  subst hB hb' hK'
  exact h

open Classical in
/-- **The terms with the averages on either side form a family**, with the constant and the numbers multiplied by
`2^{lQ + rQ}`. -/
theorem family_Q_all {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ}
    {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {M : I → Quad S N → Module.End ℂ (Fine → Mat)}
    (hF : IsWalkFamily G sourceKind sourceKind 𝔔 B p δ ω b (fun ι Φ => LinearMap.toContinuousLinearMap (M ι Φ)))
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hr0f : ∀ ι, (ω ι).first.2 = 0) (hr0l : ∀ ι, (ω ι).last.2 = 0)
    (hvan : ∀ ι Φ f (y : Bp S), y.1 ∉ enl (ω ι).first.1 4 → ∀ x ∈ blockOf y, M ι Φ f x = 0)
    (hread : ∀ ι Φ (g g' : Fine → Mat), (∀ x, SmallFieldBlocks.bc S.toDomSeq x ∈ enl (ω ι).last.1 4 → g x = g' x) →
      M ι Φ g = M ι Φ g')
    (hW2 : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ z : Cube S hM hR, (z, 0) ∈ (ω ι).cubes →
      ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl z 4 → ∀ (x : Fine) (Z : Mat),
        ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hQG : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ z : Cube S hM hR, (z, 0) ∈ (ω ι).cubes →
      ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl z 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)))
    (lQ rQ : Bool) :
    IsWalkFamily G (if rQ then pointDataKind (N := N) (S := S) else sourceKind)
      (if lQ then pointDataKind (N := N) (S := S) else sourceKind) 𝔔
      ((2 : ℝ) ^ (lQ.toNat + rQ.toNat) * B) p δ ω (fun ι => (2 : ℝ) ^ (lQ.toNat + rQ.toNat) * b ι)
      (fun ι Φ => LinearMap.toContinuousLinearMap ((if lQ then Qd S Φ.U else 1) * M ι Φ *
        (if rQ then Qsd S Φ.U else 1))) := by
  have hfirst : ∀ ι, ((ω ι).first.1, 0) ∈ (ω ι).cubes := fun ι => by
    have h := List.head_mem (ω ι).ne
    have e : (ω ι).first = ((ω ι).first.1, 0) := Prod.ext rfl (hr0f ι)
    rw [← e]
    exact h
  have hlast : ∀ ι, ((ω ι).last.1, 0) ∈ (ω ι).cubes := fun ι => by
    have h := List.getLast_mem (ω ι).ne
    have e : (ω ι).last = ((ω ι).last.1, 0) := Prod.ext rfl (hr0l ι)
    rw [← e]
    exact h
  have hR := family_Qsd_right hF hnn hr0l hread
    (fun ι Φ hΦ y hy hy4 x Z => (hW2 ι Φ hΦ _ (hlast ι) y hy hy4 x Z).2)
    (fun ι Φ hΦ y hy hy4 => hQG ι Φ hΦ _ (hlast ι) y hy hy4)
  cases lQ <;> cases rQ
  · refine hF.cast (by norm_num) (fun ι => by norm_num) (fun ι Φ => ?_)
    show LinearMap.toContinuousLinearMap (M ι Φ) = LinearMap.toContinuousLinearMap (1 * M ι Φ * 1)
    rw [one_mul, mul_one]
  · refine hR.cast (by norm_num) (fun ι => by norm_num) (fun ι Φ => ?_)
    ext f : 1
    rfl
  · refine (family_Qd_left hF hnn hr0f hvan
      (fun ι Φ hΦ y hy hy4 x Z => (hW2 ι Φ hΦ _ (hfirst ι) y hy hy4 x Z).1)
      (fun ι Φ hΦ y hy hy4 => hQG ι Φ hΦ _ (hfirst ι) y hy hy4)).cast (by norm_num) (fun ι => by norm_num)
      (fun ι Φ => ?_)
    ext f : 1
    rfl
  · refine (family_Qd_left hR hnn hr0f (fun ι Φ f y hy x hx => hvan ι Φ _ y hy x hx)
      (fun ι Φ hΦ y hy hy4 x Z => (hW2 ι Φ hΦ _ (hfirst ι) y hy hy4 x Z).1)
      (fun ι Φ hΦ y hy hy4 => hQG ι Φ hΦ _ (hfirst ι) y hy hy4)).cast (by norm_num; ring)
      (fun ι => by norm_num; ring) (fun ι Φ => ?_)
    ext f : 1
    rfl

/-- **An expansion of `M` gives one of `Lq·M·Rq`.** -/
theorem expansion_Q {I : Type*} (M : I → Quad S N → Module.End ℂ (Fine → Mat))
    (Lq Rq : Quad S N → Module.End ℂ (Fine → Mat)) (Φ : Quad S N) (T : Module.End ℂ (Fine → Mat))
    (h : ∀ f, HasSum (fun ι => M ι Φ f) (T f)) :
    IsWalkExpansion (fun (ι : I) (Φ' : Quad S N) => LinearMap.toContinuousLinearMap (Lq Φ' * M ι Φ' * Rq Φ')) Φ
      (LinearMap.toContinuousLinearMap (Lq Φ * T * Rq Φ)) := by
  intro f
  exact (LinearMap.toContinuousLinearMap (Lq Φ)).hasSum (h (Rq Φ f))

end CoreLean.WalkFamilies
