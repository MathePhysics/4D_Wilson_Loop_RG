module

public import CoreLean.WilsonLoop.Proof.TrivialRegularSum
import CoreLean.WilsonLoop.Core.LabelNoLargeFieldsAt
import CoreLean.WilsonLoop.Proof.InnerRegularLayers
import CoreLean.WilsonLoop.Proof.StoppedActionData

/-!
# Geometric decay of the first regular family through a full order

## Main statement

`DensityCouplings.HasRegularValues.norm_sum_first_through_le` bounds the first family
of [WL] `eq:regular-part` through order `l`, with its counterterms. Each determining
point of layer `m` retains the weight `(L ^ (-b)) ^ (m - l)` of the geometric tail in
Supplement `prop:two-run-stopping`. The large-field region need only be empty at `l`.

## Implementation notes

At each order `p = j + 1 ≤ l`, the inner region is the full torus. In Core
`eq:theorem-two` the collar therefore vanishes. After exchanging the sums, layers
below `l` are empty, and on each remaining layer the lag splits as
`m - p = (m - l) + (l - p)`. Only the powers with exponent `l - p` are summed
geometrically.

## Application

In Supplement `prop:two-run-stopping` the cuts are `l` and `l + 1` in the two runs.
Each bound uses the couplings of the density whose exponent is being read. For a
field in the term's history at which its test function does not vanish,
`CoreTerm.HasRegularValues` supplies the estimate at the background. The cutoffs
come from `CoreTerm.IsDensityTerm.cutoff` for that same density.

For `4c ≤ b log L` the retained weight is at most `exp (-4c (m - l))` on the
contributing layers of the first run, with both indices shifted by one in the second.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {N n l : ℕ} {C : CubeSystem} {P : Type*} {G : GaugeGroup N}
  (T : TermAction N C P) (D : DensityCouplings N C) (d : Label C n)
  (a : ℂ) (hG : G.LieInput) (U : Config N C.size)

/-- If the inner region fills the torus, the cutoff of Core `def:density`(i) is
admissible for Core `eq:theorem-two` on the whole torus. -/
theorem Label.AreCutoffs.isRegionCutoff_univ {d : Label C n} {φ : ℕ → Site C.size → ℝ}
    (hcut : d.AreCutoffs φ) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hi : d.innerΛ p (hpn.trans d.ord_le) = univ) :
    C.IsRegionCutoff p (hpn.trans d.ord_le) univ (φ p) := by
  have hc := hcut p (hpn.trans d.ord_le) hp hpn
  exact ⟨hc.nonneg, hc.le_one, fun x _ ↦ hc.eq_one x (hi ▸ mem_univ _),
    fun x hx ↦ (hx (CubeGrid.subset_enlargeSites _ _ _ (mem_univ x))).elim⟩

variable {D d a hG U} in
/-- The first family at one full inner region in Supplement `prop:two-run-stopping`.
The estimate of Core `eq:theorem-two` and the cutoffs of Core `def:density`(i) are
assumed here. The count is over the actual layers of the label. -/
private theorem DensityCouplings.HasRegularValues.norm_first_le_of_innerΛ_eq_univ
    {E b : ℝ} (hV : D.HasRegularValues d a hG E b U) (hcut : d.AreCutoffs T.cutoff)
    {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (hi : d.innerΛ p (hpn.trans d.ord_le) = univ) :
    ‖(∑ z ∈ (C.cells p (hpn.trans d.ord_le)).pointsIn (d.innerΛ p (hpn.trans d.ord_le)),
        ((D.E p (hpn.trans d.ord_le)).sumIn a hG (d.Λ p) U z -
          (D.E p (hpn.trans d.ord_le)).sumIn a hG (d.Λ p) 1 z)) -
      (D.β p : ℂ) * weightedAction (T.cutoff p) U‖ ≤
    E * ∑ m : Fin (n + 1) with p ≤ m.val,
      ((C.L : ℝ) ^ (-b)) ^ (m.val - p) *
        (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) := by
  rw [hi]
  refine (hV p _ hp hpn univ _ (.inl hi.symm) (hcut.isRegionCutoff_univ hp hpn hi)).trans_eq ?_
  refine congrArg (E * ·) <| sum_congr rfl fun m hm ↦ ?_
  have hpm : p ≤ m.val := (mem_filter.mp hm).2
  rw [DomainSeq.layerCellCount_eq_zero_of_disjoint _ _
      (sdiff_disjoint.mono_right (subset_univ _)), Nat.cast_zero, add_zero,
    DomainSeq.layerCount_univ, ← Nat.cast_sub hpm, neg_mul_eq_neg_mul,
    Real.rpow_mul_natCast (by positivity)]

/-- Below the cut in Supplement `prop:two-run-stopping`, the next domain is full,
so Core `eq:layers` leaves no determining point at this order. -/
private theorem Label.layer_eq_empty_of_Z_eq_empty (hZ : d.Z l = ∅)
    {m : ℕ} (hm : m < l) (hmk : m ≤ C.k) :
    d.toDomainSeq.layer m hmk = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have hz' := (mem_sdiff.mp (d.toDomainSeq.mem_layer.mp hz)).2
  rw [d.toDomainSeq_Ω, Label.Ω_eq_univ_of_Z_eq_empty hZ hm] at hz'
  exact hz' (mem_univ _)

/-- Sum the layer weights of Core `eq:theorem-two` through the cut in Supplement
`prop:two-run-stopping`. Empty layers contribute zero even when the natural subtraction
in the retained exponent truncates. -/
private theorem Label.sum_first_layer_weights_through_le (hZ : d.Z l = ∅)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    ∑ j : Fin n with j.val < l, ∑ m : Fin (n + 1) with j.val + 1 ≤ m.val,
      q ^ (m.val - (j.val + 1)) *
        (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) ≤
    (1 - q)⁻¹ * ∑ m : Fin (n + 1),
      (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) *
        q ^ (m.val - l) := by
  rw [sum_comm' (t' := univ)
    (s' := fun m : Fin (n + 1) ↦ {j : Fin n | j.val < l ∧ j.val + 1 ≤ m.val})
    (by intro j m; simp), mul_sum]
  refine sum_le_sum fun m _ ↦ ?_
  rcases lt_or_ge m.val l with hm | hm
  · simp [d.layer_eq_empty_of_Z_eq_empty hZ hm]
  · -- At fixed m the residual exponents l - (j + 1) are distinct.
    have hsum : ∑ j : Fin n with j.val < l ∧ j.val + 1 ≤ m.val,
        q ^ (l - (j.val + 1)) ≤ (1 - q)⁻¹ := by
      refine sum_pow_le_inv_one_sub_of_injOn hq hq₁ ?_
      intro i hi j hj hij
      have hi' := (mem_filter.mp hi).2.1
      have hj' := (mem_filter.mp hj).2.1
      dsimp only at hij
      exact Fin.ext (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)))
    rw [sum_mul]
    refine le_of_eq <| sum_congr rfl fun j hj ↦ ?_
    have hjl := (mem_filter.mp hj).2.1
    rw [show m.val - (j.val + 1) = (l - (j.val + 1)) + (m.val - l) by omega,
      pow_add, mul_right_comm, mul_assoc]

/-- The early first family in Supplement `prop:two-run-stopping`, with the flat values
and the counterterms subtracted as in [WL] `eq:regular-part`. The pointwise estimate
with `E ≥ 0` and `b > 0` is assumed here (expected from Core `eq:theorem-two` on the
tested background of the same density). The cutoffs are assumed as in Core
`def:density`(i), and fullness through `l ≤ n` as in Supplement `prop:two-run-stopping`.
Later orders may have large fields. -/
theorem DensityCouplings.HasRegularValues.norm_sum_first_through_le
    {E b : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hV : D.HasRegularValues d a hG E b U) (hcut : d.AreCutoffs T.cutoff)
    (hl : l ≤ n) (hZ : d.Z l = ∅) :
    ‖∑ j : Fin n with j.val < l,
        ((∑ z ∈ (C.cells (j + 1) (d.succ_le_k j)).pointsIn (d.innerΛ (j + 1) (d.succ_le_k j)),
           ((D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) U z -
             (D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) 1 z)) -
           (D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U)‖ ≤
      E * (1 - (C.L : ℝ) ^ (-b))⁻¹ *
        ∑ m : Fin (n + 1),
          (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) *
            ((C.L : ℝ) ^ (-b)) ^ (m.val - l) := by
  have hL : (1 : ℝ) < C.L := by exact_mod_cast C.one_lt_L
  have hq : 0 ≤ (C.L : ℝ) ^ (-b) := Real.rpow_nonneg (by positivity) _
  have hq₁ := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hb)
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_left (d.sum_first_layer_weights_through_le hZ hq hq₁) hE)
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hjl : j.val + 1 ≤ l := (mem_filter.mp hj).2
  exact hV.norm_first_le_of_innerΛ_eq_univ T hcut (Nat.succ_pos _) (hjl.trans hl)
    (Label.innerΛ_eq_univ_of_Z_eq_empty hZ hjl)

end CoreLean.WilsonLoop
