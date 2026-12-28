module

public import CoreLean.BGC1
public import CoreLean.HoloOsgood5
public import CoreLean.LAChartTransport
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeTQTransport
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldConfig
public import CoreLean.LAIVReal
public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LAPairQY
public import CoreLean.LAScaleSmall
public import CoreLean.LASmallFamily
public import CoreLean.LAStepTerms
public import CoreLean.ParameterContinuity
public import CoreLean.LACubeScale2
public import CoreLean.LACube0Map

@[expose] public section

/-! # The inner domain of `□₀` is a cell

BALABAN_CORE.tex, `prop:cube-gauge` and the grid maps: the inner domain `Ω° = retainedSupportInner(□₀)` (the union of
the cells of the side `a = M₁a₀` in `□₀` at a distance at least `r = (21 + 5R₁)a` from the complement) has, as its
fine sites, those of the cell of the side `2(6s − r)` about the centre `p` of `□₀ = cell(12s, p)`, `s = L^{m_M+n}a₀`:
* a point `x` of `□₀` at a distance at least `r` from the complement lies within `6s − r` of `p` (`deep_of_far`: else
  a point outside `□₀` within `r` of `x` is obtained by moving one coordinate outward, `circle_push`);
* a fine site within `6s − r` of `p` lies in a cell of `Ω°`: the cell of the lattice point nearest to it
  (`exists_near` for the odd `M₁`), whose points are within `6s − r` of `p`, since the offset of the cell from `p` is an
  odd multiple of `a/2` and `2(6s − r)` an even multiple of `a` (`parity_bound`).
* `circle_push`, `deep_of_far`, `parity_bound`, `inner_cube0_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A point of the circle within `R₀` but not within `R₀ − r` of `0` is within `r` of a point beyond `R₀`.** -/
lemma circle_push {ℓ : ℝ} [Fact (0 < ℓ)] {R₀ r : ℝ} (hrR : r ≤ R₀) (hℓ : 2 * R₀ + r ≤ ℓ) (u : AddCircle ℓ)
    (hu : ‖u‖ ≤ R₀) (hu' : R₀ - r < ‖u‖) : ∃ w : AddCircle ℓ, R₀ < ‖w‖ ∧ ‖u - w‖ < r := by
  have hℓ0 : (0 : ℝ) < ℓ := Fact.out
  set θ := StepCubes.rep ℓ u with hθ
  have hθm := StepCubes.rep_mem ℓ u
  have hcoe : ((θ : ℝ) : AddCircle ℓ) = u := StepCubes.coe_rep ℓ u
  have hθa : |θ| ≤ ℓ / 2 := abs_le.2 ⟨hθm.1, hθm.2.le⟩
  have hnu : ‖u‖ = |θ| := by
    rw [← hcoe]; exact (AddCircle.norm_coe_eq_abs_iff ℓ hℓ0.ne').2 (by rw [abs_of_pos hℓ0]; exact hθa)
  set d := ‖u‖ with hd
  set δ := (R₀ - d + r) / 2 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith only [hu, hu', hrR]
  have hδr : δ < r := by rw [hδ]; linarith only [hu']
  have hdδ : R₀ < d + δ := by rw [hδ]; linarith only [hu']
  have hdδℓ : d + δ ≤ ℓ / 2 := by rw [hδ]; linarith only [hu, hℓ]
  rcases le_or_gt 0 θ with hθ0 | hθ0
  · refine ⟨((θ + δ : ℝ) : AddCircle ℓ), ?_, ?_⟩
    · have habs : |θ + δ| = d + δ := by rw [abs_of_nonneg (by linarith only [hθ0, hδ0]), hnu, abs_of_nonneg hθ0]
      rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ0.ne').2 (by rw [habs, abs_of_pos hℓ0]; exact hdδℓ), habs]
      exact hdδ
    · rw [← hcoe, ← AddCircle.coe_sub]
      refine (norm_coe_le _).trans_lt ?_
      rw [show θ - (θ + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
      exact hδr
  · refine ⟨((θ - δ : ℝ) : AddCircle ℓ), ?_, ?_⟩
    · have habs : |θ - δ| = d + δ := by
        rw [abs_of_neg (by linarith only [hθ0, hδ0]), hnu, abs_of_neg hθ0]; ring
      rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ0.ne').2 (by rw [habs, abs_of_pos hℓ0]; exact hdδℓ), habs]
      exact hdδ
    · rw [← hcoe, ← AddCircle.coe_sub]
      refine (norm_coe_le _).trans_lt ?_
      rw [show θ - (θ - δ) = δ by ring, abs_of_nonneg hδ0]
      exact hδr

/-- **A point of the cell of the half side `R₀` about `p` at a distance at least `r` from the complement of the
cell lies within `R₀ − r` of `p`.** -/
lemma deep_of_far {ℓ : ℝ} [Fact (0 < ℓ)] {R₀ r : ℝ} (hrR : r ≤ R₀) (hℓ : 2 * R₀ + r ≤ ℓ)
    {x p : Tor ℓ} (hx : ‖x - p‖ ≤ R₀) (hfar : ∀ y : Tor ℓ, R₀ < ‖y - p‖ → r ≤ ‖x - y‖) : ‖x - p‖ ≤ R₀ - r := by
  refine (pi_norm_le_iff_of_nonneg (by linarith only [hrR])).2 fun ν => ?_
  by_contra hc
  push Not at hc
  have hν : ‖(x - p) ν‖ ≤ R₀ := (norm_le_pi_norm (x - p) ν).trans hx
  obtain ⟨w, hw, hxw⟩ := circle_push hrR hℓ ((x - p) ν) hν hc
  set y : Tor ℓ := Function.update x ν (p ν + w) with hy
  have hyp : R₀ < ‖y - p‖ := by
    refine hw.trans_le ?_
    have := norm_le_pi_norm (y - p) ν
    rw [Pi.sub_apply, hy, Function.update_self, add_sub_cancel_left] at this
    exact this
  have hxy : ‖x - y‖ < r := by
    refine lt_of_le_of_lt ?_ hxw
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
    by_cases hμ : μ = ν
    · subst hμ
      rw [Pi.sub_apply, hy, Function.update_self, Pi.sub_apply, sub_add_eq_sub_sub]
    · rw [Pi.sub_apply, hy, Function.update_of_ne hμ, sub_self, norm_zero]
      exact norm_nonneg _
  exact absurd (hfar y hyp) (not_le.2 hxy)

/-- **An odd multiple of `A` within `Ae + A − 1` of `0`, `e` even, is within `Ae − A`.** -/
lemma parity_bound {A u e : ℤ} (hA : 0 < A) (hu : Odd u) (he : Even e) (h : |A * u| ≤ A * e + A - 1) :
    |A * u| + A ≤ A * e := by
  rw [abs_mul, abs_of_pos hA] at h ⊢
  have h1 : |u| ≤ e := by
    by_contra hc
    push Not at hc
    have h2 : A * (e + 1) ≤ A * |u| := mul_le_mul_of_nonneg_left (by omega) hA.le
    linarith only [h, h2]
  have h3 : |u| ≤ e - 1 := by
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := he
    rcases abs_cases (2 * i + 1) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h1 ⊢ <;> omega
  have h5 : A * |u| ≤ A * (e - 1) := mul_le_mul_of_nonneg_left h3 hA.le
  linarith only [h5]

/-- **The fine sites of the inner domain of `□₀` are those of the cell of the side `2(6s − r)` about its centre**,
`s = L^{m_M+n}a₀`, `r = (21 + 5R₁)L^m a₀` (see the module documentation). -/
theorem inner_cube0_iff (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {m R₁ : ℕ}
    (hm : m ≤ S.mM + n) (hρ : (21 + 5 * R₁) * S.L ^ m ≤ 6 * S.L ^ (S.mM + n))
    (hN : 60 * S.L ^ (S.mM + n) < SequenceAverages.N0 S) (x : Site (SequenceAverages.N0 S)) :
    S.ef x ∈ RetainedVariational.retainedSupportInner S m R₁ (cube0 S n k) ↔
      S.ef x ∈ cell (2 * (6 * stepSide S n - (21 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * SequenceAverages.a0 S)))
        (cornerPt S n k) := by
  set P : ℕ := S.L ^ (S.mM + n) with hP
  set A₀ : ℕ := S.L ^ m with hA₀
  set Q₀ : ℕ := S.L ^ (S.mM + n - m) with hQ₀
  set ρ : ℕ := (21 + 5 * R₁) * A₀ with hρdef
  set s := stepSide S n with hsdef
  set a := (S.L : ℝ) ^ m * SequenceAverages.a0 S with hadef
  set r := (21 + 5 * (R₁ : ℝ)) * a with hrdef
  set p := cornerPt S n k with hpdef
  have ha0 := CoreLean.SequenceAverages.a0_pos S
  have hs : s = (P : ℝ) * SequenceAverages.a0 S := CoreLean.RetainedSmallField.stepSide_eq S n
  have haA : a = (A₀ : ℝ) * SequenceAverages.a0 S := by rw [hadef, hA₀]; push_cast; ring
  have hr : r = (ρ : ℝ) * SequenceAverages.a0 S := by rw [hrdef, haA, hρdef]; push_cast; ring
  have hPQ : P = A₀ * Q₀ := by rw [hP, hA₀, hQ₀, ← pow_add]; congr 1; omega
  have hA1 : 1 ≤ A₀ := Nat.one_le_pow _ _ S.Lpos
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ S.Lpos
  have hρP : ρ ≤ 6 * P := hρ
  have hℓ : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * SequenceAverages.a0 S :=
    ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)
  have hℓpos : (0 : ℝ) < ellT S.L S.mT := Fact.out
  have hNR : (60 : ℝ) * P < SequenceAverages.N0 S := by exact_mod_cast hN
  have hρR : (ρ : ℝ) ≤ 6 * P := by exact_mod_cast hρP
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hc0 : cube0 S n k = cell (2 * (6 * s)) p := cube0_eq_cell S hn k
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrR : r ≤ 6 * s := by
    rw [hr, hs]
    have := mul_le_mul_of_nonneg_right hρR ha0.le
    linarith only [this]
  have hℓs : 2 * (6 * s) + r ≤ ellT S.L S.mT := by
    rw [hℓ, hr, hs]
    have h1 := mul_le_mul_of_nonneg_right hρR ha0.le
    have h2 := mul_le_mul_of_nonneg_right hNR.le ha0.le
    linarith only [h1, h2, mul_nonneg hP0 ha0.le]
  constructor
  · -- a site of a cell of the inner domain is far from the complement, hence within `6s − r` of `p`
    intro hx
    simp only [RetainedVariational.retainedSupportInner, Set.mem_iUnion] at hx
    obtain ⟨c, ⟨hcL, hcW, hfar⟩, hxc⟩ := hx
    have hxW : S.ef x ∈ cube0 S n k := hcW hxc
    rw [hc0, mem_cell] at hxW
    rw [mem_cell]
    have h := deep_of_far (R₀ := 6 * s) (r := r) hrR hℓs (x := S.ef x) (p := p) (by linarith only [hxW])
      (fun y hy => by
        have hy' : y ∉ cube0 S n k := by rw [hc0, mem_cell]; intro h'; linarith only [h', hy]
        have := hfar (S.ef x) hxc y hy'
        rwa [dist_eq_norm] at this)
    linarith only [h]
  · -- a fine site within `6s − r` of `p` lies in the cell of its nearest lattice point, a cell of the inner domain
    intro hx
    rw [mem_cell] at hx
    set z := crd S 0 (kPt S n k) with hzdef
    have hz : S.ef z = kPt S n k := by
      have hkL := kPt_lat S n k
      rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
      exact ef_crd_of_lat S hkL
    have hxW : S.ef x ∈ cell (2 * (6 * s)) (fun ν => S.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT))) := by
      rw [mem_cell]
      have e : (fun ν => S.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT))) = p := by
        rw [hpdef, cornerPt_eq_offset, hz]
      rw [e]
      linarith only [hx, hr0]
    have hw7 := WGrid.cube0_site_near S P hs hxW
    set w : Fin 4 → ℤ := fun ν => (x ν - z ν).valMinAbs with hwdef
    have hxw : x = ofs z w := ofs_vma z x
    have hNZ : (60 * (P : ℤ)) < (SequenceAverages.N0 S : ℤ) := by exact_mod_cast hN
    have hwN : ∀ i, 2 * |w i| < (SequenceAverages.N0 S : ℤ) := fun i => by
      have := hw7 i
      have hP0' : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
      linarith only [this, hNZ, hP0']
    -- the coordinates of `x − p`
    have hxk : ∀ ν, S.ef x ν = kPt S n k ν + ((((w ν : ℝ) * SequenceAverages.a0 S) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      intro ν
      have h1 := ef_ofs S z w hwN ν
      rw [← hxw] at h1
      rw [hz] at h1
      exact h1
    have hpk : ∀ ν, p ν = kPt S n k ν + ((s / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
      intro ν; rw [hpdef, cornerPt_eq_offset, ← hsdef]
    have hxp : ∀ ν, S.ef x ν - p ν =
        ((((w ν : ℝ) * SequenceAverages.a0 S - s / 2) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      intro ν
      rw [hxk, hpk, AddCircle.coe_sub]
      exact add_sub_add_left_eq_sub _ _ _
    -- in integers: `|2w − P| ≤ 2(6P − ρ)`
    have hwb : ∀ ν, |2 * w ν - (P : ℤ)| ≤ 2 * (6 * (P : ℤ) - ρ) := by
      intro ν
      have e1 : (w ν : ℝ) * SequenceAverages.a0 S - s / 2 = ((2 * w ν - (P : ℤ) : ℤ) : ℝ) * (SequenceAverages.a0 S / 2) := by
        rw [hs]; push_cast; ring
      have hsmall : |(w ν : ℝ) * SequenceAverages.a0 S - s / 2| ≤ ellT S.L S.mT / 2 := by
        rw [e1, abs_mul, abs_of_pos (by linarith only [ha0] : (0 : ℝ) < SequenceAverages.a0 S / 2), hℓ]
        have h7 : |((2 * w ν - (P : ℤ) : ℤ) : ℝ)| ≤ 15 * (P : ℝ) := by
          have := hw7 ν
          have h' : |2 * w ν - (P : ℤ)| ≤ 15 * (P : ℤ) := by
            rw [abs_le] at this ⊢; constructor <;> linarith only [this.1, this.2, Int.natCast_nonneg P]
          exact_mod_cast h'
        have h8 := mul_le_mul_of_nonneg_right h7 (by linarith only [ha0] : (0 : ℝ) ≤ SequenceAverages.a0 S / 2)
        have h9 := mul_le_mul_of_nonneg_right hNR.le ha0.le
        linarith only [h8, h9, mul_nonneg hP0 ha0.le]
      have hn1 : ‖S.ef x ν - p ν‖ ≤ 6 * s - r := by
        have := norm_le_pi_norm (S.ef x - p) ν
        rw [Pi.sub_apply] at this
        linarith only [this, hx]
      rw [hxp, (AddCircle.norm_coe_eq_abs_iff _ hℓpos.ne').2
        (by rw [abs_of_pos hℓpos]; exact hsmall), e1, abs_mul,
        abs_of_pos (by linarith only [ha0] : (0 : ℝ) < SequenceAverages.a0 S / 2), hr, hs] at hn1
      have h2 : |((2 * w ν - (P : ℤ) : ℤ) : ℝ)| * (SequenceAverages.a0 S / 2) ≤
          ((2 * (6 * (P : ℤ) - ρ) : ℤ) : ℝ) * (SequenceAverages.a0 S / 2) := by
        push_cast at hn1 ⊢; linarith only [hn1]
      have h3 := le_of_mul_le_mul_right h2 (by linarith only [ha0])
      rw [← Int.cast_abs] at h3
      exact_mod_cast h3
    -- the lattice point nearest to `x`
    have hA0z : (0 : ℤ) < (A₀ : ℤ) := by exact_mod_cast hA1
    have hAodd : Odd (A₀ : ℤ) := (Int.odd_coe_nat _).2 S.L_odd.pow
    have hQodd : Odd (Q₀ : ℤ) := (Int.odd_coe_nat _).2 S.L_odd.pow
    choose q hq using fun ν => BoxGeometry.exists_near hA0z hAodd (w ν)
    set c : Tor (ellT S.L S.mT) := fun ν => kPt S n k ν +
      ((((q ν : ℝ) * SequenceAverages.a0 S) : ℝ) : AddCircle (ellT S.L S.mT)) with hcdef
    have hcL : c ∈ Lat (ellT S.L S.mT) a := by
      intro ν
      obtain ⟨t, ht⟩ := (hq ν).1
      refine ⟨(Q₀ : ℤ) * ((k ν : ℕ) : ℤ) + t, ?_⟩
      show kPt S n k ν + ((((q ν : ℝ) * SequenceAverages.a0 S) : ℝ) : AddCircle (ellT S.L S.mT)) = _
      unfold kPt
      rw [← AddCircle.coe_add, ← hsdef, hs, ht, haA, hPQ]
      push_cast
      ring_nf
    have hxc : S.ef x ∈ cell a c := by
      rw [mem_cell]
      refine (pi_norm_le_iff_of_nonneg (by rw [haA]; positivity)).2 fun ν => ?_
      have e : S.ef x ν - c ν = ((((w ν - q ν : ℤ) : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := by
        rw [hxk, hcdef, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
        push_cast; ring_nf
      rw [Pi.sub_apply, e]
      refine (norm_coe_le _).trans ?_
      have h2 : (2 * |((w ν - q ν : ℤ) : ℝ)|) ≤ (A₀ : ℝ) - 1 := by
        have h3 : 2 * |w ν - q ν| ≤ (A₀ : ℤ) - 1 := by
          rcases abs_cases (w ν - q ν) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
            linarith only [(hq ν).2.1, (hq ν).2.2]
        have h4 : ((2 * |w ν - q ν| : ℤ) : ℝ) ≤ (((A₀ : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h3
        push_cast at h4 ⊢
        exact h4
      rw [abs_mul, abs_of_pos ha0, haA]
      have h5 := mul_le_mul_of_nonneg_right h2 ha0.le
      linarith only [h5, ha0]
    -- the cell of `c` lies within `6s − r` of `p`
    have hcp : ∀ ν, ‖c ν - p ν‖ ≤ 6 * s - r - a / 2 := by
      intro ν
      obtain ⟨t, ht⟩ := (hq ν).1
      have e : c ν - p ν = ((((2 * q ν - (P : ℤ) : ℤ) : ℝ) * (SequenceAverages.a0 S / 2) : ℝ) :
          AddCircle (ellT S.L S.mT)) := by
        rw [hcdef, hpk, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, hs]
        push_cast; ring_nf
      have hpar := parity_bound (A := (A₀ : ℤ)) (u := 2 * t - (Q₀ : ℤ)) (e := 2 * (6 * (Q₀ : ℤ) - (21 + 5 * (R₁ : ℤ))))
        hA0z (by obtain ⟨j, hj⟩ := hQodd; exact ⟨t - j - 1, by rw [hj]; ring⟩) (even_two_mul _) (by
          have e1 : (A₀ : ℤ) * (2 * t - (Q₀ : ℤ)) = 2 * q ν - (P : ℤ) := by rw [ht, hPQ]; push_cast; ring
          have e2 : (A₀ : ℤ) * (2 * (6 * (Q₀ : ℤ) - (21 + 5 * (R₁ : ℤ)))) = 2 * (6 * (P : ℤ) - ρ) := by
            rw [hPQ, hρdef]; push_cast; ring
          rw [e1, e2]
          have h1 := hwb ν
          have h2 := (hq ν).2
          rw [abs_le] at h1 ⊢
          constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2])
      have e1 : (A₀ : ℤ) * (2 * t - (Q₀ : ℤ)) = 2 * q ν - (P : ℤ) := by rw [ht, hPQ]; push_cast; ring
      have e2 : (A₀ : ℤ) * (2 * (6 * (Q₀ : ℤ) - (21 + 5 * (R₁ : ℤ)))) = 2 * (6 * (P : ℤ) - ρ) := by
        rw [hPQ, hρdef]; push_cast; ring
      rw [e1, e2] at hpar
      have hparR : (|((2 * q ν - (P : ℤ) : ℤ) : ℝ)|) + (A₀ : ℝ) ≤ 2 * (6 * (P : ℝ) - ρ) := by
        have := (show ((|2 * q ν - (P : ℤ)| + (A₀ : ℤ) : ℤ) : ℝ) ≤ ((2 * (6 * (P : ℤ) - ρ) : ℤ) : ℝ) by
          exact_mod_cast hpar)
        push_cast at this ⊢
        exact this
      rw [e]
      refine (norm_coe_le _).trans ?_
      rw [abs_mul, abs_of_pos (by linarith only [ha0] : (0 : ℝ) < SequenceAverages.a0 S / 2), hs, hr, haA]
      have h6 := mul_le_mul_of_nonneg_right hparR (by linarith only [ha0] : (0 : ℝ) ≤ SequenceAverages.a0 S / 2)
      linarith only [h6]
    have hgood : ∀ y ∈ cell a c, ‖y - p‖ ≤ 6 * s - r := by
      intro y hy
      rw [mem_cell] at hy
      refine (pi_norm_le_iff_of_nonneg (by linarith only [hrR])).2 fun ν => ?_
      have h1 := norm_sub_le_norm_sub_add_norm_sub (y ν) (c ν) (p ν)
      have h2 : ‖y ν - c ν‖ ≤ a / 2 := (norm_le_pi_norm (y - c) ν).trans hy
      rw [Pi.sub_apply]
      linarith only [h1, h2, hcp ν]
    simp only [RetainedVariational.retainedSupportInner, Set.mem_iUnion]
    refine ⟨c, ⟨hcL, fun y hy => ?_, fun y hy y' hy' => ?_⟩, hxc⟩
    · rw [hc0, mem_cell]
      have := hgood y hy
      linarith only [this, hr0]
    · rw [hc0, mem_cell] at hy'
      push Not at hy'
      have h1 := hgood y hy
      have h2 := norm_sub_le_norm_sub_add_norm_sub y' y p
      rw [norm_sub_rev y' y] at h2
      rw [dist_eq_norm]
      linarith only [h1, h2, hy']

end GridMaps
end CoreLean
