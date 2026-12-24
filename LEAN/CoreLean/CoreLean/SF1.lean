module

public import CoreLean.ParametrixEntries
public import CoreLean.WalkUnitsL2WDD
public import CoreLean.RetainedUnitCurrent

@[expose] public section

/-! # `lem:step-field`, SF1: the bound of (i)

BALABAN_CORE.tex, proof of `lem:step-field`(i): the bonds `c'` on which `𝔟` does not vanish are bonds of the layer `n`
whose first ends are points of the layer `n`, `a_n‖𝔟(c')‖ ≤ ‖𝔟‖_{∞,(−1)}`; by `lem:distance`(ii) the weighted distance of
such a first end from a point `y` at scale `j` is at least `RM·max{0, n − j − 1} ≥ 27M·max{0, n − j − 1}`
(`pow_sc_le_dF`); splitting `e^{−δ₅d} = e^{−½δ₅d}e^{−½δ₅d}` and summing one factor by `eq:summation` (`block_summation`),
a point being the first end of at most four bonds of the layer `n` (`fiber_scale_card_le`), the right side of
`eq:parameter-decay` is at most `4C₁₉c₁(½, δ₅)e^{112κ₁}‖𝔟‖_{∞,(−1)}ω_M^{max{0, n−j−1}}`, `ω_M = e^{−(27/2)δ₅M}`.
* `fiber_scale_card_le`, `dB_ge_layers`, `step_field_sum_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet.LayerBump

variable {N : ℕ} {S : SeqDom}

open Classical in
/-- **At most four bonds of a given scale have a given first end.** -/
lemma fiber_scale_card_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (y : Bp S) (n : ℕ) :
    (Finset.univ.filter fun c : LBond S => layerInitialCenter c = y ∧ c.scale = n).card ≤ 4 := by
  have hinj : Set.InjOn (fun c : LBond S => c.1.2.2)
      ((Finset.univ.filter fun c : LBond S => layerInitialCenter c = y ∧ c.scale = n : Finset _) :
        Set (LBond S)) := by
    intro c hc c' hc' h
    have hm := (Finset.mem_filter.mp hc).2
    have hm' := (Finset.mem_filter.mp hc').2
    have hc1 : initialFine S c = y.1 := by rw [← layerInitialCenter_val S hRM c, hm.1]
    have hc1' : initialFine S c' = y.1 := by rw [← layerInitialCenter_val S hRM c', hm'.1]
    have hscale : c.scale = c'.scale := by rw [hm.2, hm'.2]
    have hpt : c.1.2.1 = c'.1.2.1 := by
      rw [← ef_initialFine S c, ← ef_initialFine S c', hc1, hc1']
    exact Subtype.ext (Prod.ext hscale (Prod.ext hpt h))
  calc _ ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4 := by simp

/-- **`lem:distance`(ii)**: a point at scale `n` lies at the weighted distance at least `RM(n − j − 1)` from a point at
scale `j`. -/
lemma dB_ge_layers (hL : 2 ≤ S.L) (y y' : Bp S) :
    ((S.R * S.L ^ S.mM : ℕ) : ℝ) * (((S.toDomSeq).sc y'.1 : ℝ) - (S.toDomSeq).sc y.1 - 1) ≤ dB S y y' := by
  have h := (pow_sc_le_dF S y.1 y'.1).1
  have hL1 : (1 : ℝ) < S.L := by exact_mod_cast hL
  have hLlog : 0 < Real.log S.L := Real.log_pos hL1
  have hRM : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have := S.one_le_R; have := S.Lpos; positivity
  -- take logarithms
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 := by positivity
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have e : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 y'.1 =
      Real.log S.L * (dB S y y' / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by
    simp only [dB]; ring
  rw [e] at hlog
  have h2 : Real.log S.L * (((S.toDomSeq).sc y'.1 : ℝ) - (S.toDomSeq).sc y.1 - 1) ≤
      Real.log S.L * (dB S y y' / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by linarith only [hlog]
  have h3 := le_of_mul_le_mul_left h2 hLlog
  rw [le_div_iff₀ hRM] at h3
  linarith only [h3]

open Classical in
/-- **The sum of `eq:parameter-decay` for a function on the bonds of the layer `n`** (see the module
documentation). -/
theorem step_field_sum_le (hL : 2 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM) (h27 : 27 ≤ S.R) {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*} [Fintype ι] (bond : ι → LBond S)
    (hinj : Function.Injective bond) (n : ℕ) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hlayer : ∀ i, g i ≠ 0 → (bond i).scale = n ∧ (S.toDomSeq).sc (layerInitialCenter (bond i)).1 = n)
    {Bi : ℝ} (hB0 : 0 ≤ Bi) (hB : ∀ i, (bond i).ac * g i ≤ Bi) (y : Bp S) :
    ∑ i ∈ Finset.univ.filter (fun i => g i ≠ 0),
        Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      4 * S.toContSeq.c1 (1 / 2) δ₅ * Bi *
        Real.exp (-(27 / 2 * δ₅ * (S.L ^ S.mM : ℕ))) ^ (n - (S.toDomSeq).sc y.1 - 1) := by
  set m := n - (S.toDomSeq).sc y.1 - 1 with hm
  set ω := Real.exp (-(27 / 2 * δ₅ * (S.L ^ S.mM : ℕ))) with hω
  set F := Finset.univ.filter (fun i => g i ≠ 0) with hF
  have hRM0 : (27 : ℝ) * (S.L ^ S.mM : ℕ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    push_cast; have : (27 : ℝ) ≤ S.R := by exact_mod_cast h27
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
    nlinarith only [this, h0]
  -- the distance from the layer `n`
  have hd : ∀ i ∈ F, 27 * ((S.L ^ S.mM : ℕ) : ℝ) * m ≤ dB S (layerInitialCenter (bond i)) y := by
    intro i hi
    have hgi := (Finset.mem_filter.mp hi).2
    have hsc := (hlayer i hgi).2
    have h1 := dB_ge_layers hL y (layerInitialCenter (bond i))
    rw [hsc] at h1
    have hcomm : dB S y (layerInitialCenter (bond i)) = dB S (layerInitialCenter (bond i)) y := S.dF_comm _ _
    rw [hcomm] at h1
    have hd0 : 0 ≤ dB S (layerInitialCenter (bond i)) y := S.dF_nonneg _ _
    by_cases hnj : (S.toDomSeq).sc y.1 + 1 ≤ n
    · have hm' : (m : ℝ) = (n : ℝ) - (S.toDomSeq).sc y.1 - 1 := by
        rw [hm]; push_cast [Nat.sub_sub, Nat.cast_sub hnj]; ring
      rw [hm']
      have hpos : (0 : ℝ) ≤ (n : ℝ) - (S.toDomSeq).sc y.1 - 1 := by
        have : ((S.toDomSeq).sc y.1 : ℝ) + 1 ≤ n := by exact_mod_cast hnj
        linarith
      nlinarith only [h1, hRM0, hpos]
    · have : m = 0 := by rw [hm]; omega
      rw [this, Nat.cast_zero, mul_zero]; exact hd0
  -- the split of the exponential
  have hterm : ∀ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      ω ^ m * Bi * Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
    intro i hi
    have hcomm : dB S y (layerInitialCenter (bond i)) = dB S (layerInitialCenter (bond i)) y := S.dF_comm _ _
    rw [hcomm]
    set d := dB S (layerInitialCenter (bond i)) y
    have e : Real.exp (-(δ₅ * d)) = Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) := by
      rw [← Real.exp_add]; ring_nf
    have hω : Real.exp (-(δ₅ / 2 * d)) ≤ ω ^ m := by
      rw [hω, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have := hd i hi
      nlinarith only [this, hδ]
    have hab : (bond i).ac * g i ≤ Bi := hB i
    have hab0 : 0 ≤ (bond i).ac * g i := mul_nonneg (bond i).ac_pos.le (hg i)
    rw [e]
    calc Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) * (bond i).ac * g i
        = Real.exp (-(δ₅ / 2 * d)) * ((bond i).ac * g i) * Real.exp (-(δ₅ / 2 * d)) := by ring
      _ ≤ ω ^ m * Bi * Real.exp (-(δ₅ / 2 * d)) := by
          gcongr
  -- the fibres
  have hfib : ∀ y' : Bp S, (F.filter fun i => layerInitialCenter (bond i) = y').card ≤ 4 := by
    intro y'
    have hsub : (F.filter fun i => layerInitialCenter (bond i) = y').map ⟨bond, hinj⟩ ⊆
        Finset.univ.filter fun c : LBond S => layerInitialCenter c = y' ∧ c.scale = n := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2, (hlayer i (Finset.mem_filter.mp hi'.1).2).1⟩
    have := (Finset.card_le_card hsub).trans (fiber_scale_card_le hRM y' n)
    rwa [Finset.card_map] at this
  have hsum := RetainedUnit.block_summation S (δ := δ₅ / 2) (by positivity) (by rw [show 2 * (δ₅ / 2) = δ₅ by ring]; exact hr) y
  rw [show 2 * (δ₅ / 2) = δ₅ by ring] at hsum
  have hω0 : 0 ≤ ω ^ m * Bi := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) hB0
  calc ∑ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i
      ≤ ∑ i ∈ F, ω ^ m * Bi * Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) :=
        Finset.sum_le_sum hterm
    _ = ω ^ m * Bi * ∑ y' : Bp S, ∑ i ∈ F.filter (fun i => layerInitialCenter (bond i) = y'),
          Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ = ω ^ m * Bi * ∑ y' : Bp S, ((F.filter fun i => layerInitialCenter (bond i) = y').card : ℝ) *
          Real.exp (-(δ₅ / 2 * dB S y y')) := by
        congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ω ^ m * Bi * ∑ y' : Bp S, 4 * Real.exp (-(δ₅ / 2 * dB S y y')) := by
        gcongr with y'
        exact_mod_cast hfib y'
    _ ≤ ω ^ m * Bi * (4 * S.toContSeq.c1 (1 / 2) δ₅) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = 4 * S.toContSeq.c1 (1 / 2) δ₅ * Bi * ω ^ m := by ring

end WalkFamilies
end CoreLean
