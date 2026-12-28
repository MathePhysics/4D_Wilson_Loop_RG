module

public import CoreLean.DetPolymers
public import CoreLean.FieldBoundsCongr
public import CoreLean.GridCellBase
public import CoreLean.PermCov
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # The boxes of the pairs in a union of cubes, and under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": the Hölder numbers of `def:local-divergence-form` and
of `def:pair-space` are formed over the pairs of sites whose box lies in `X`, and "the grid map carries ... the norms,
and the moduli". The box `pairBox(x, x')` is the image in the torus of the box of `ℝ⁴` with the corners
`a₀(x + lo)`, `a₀(x + hi)`, `lo = min(0, d) + min O`, `hi = max(0, d) + max O`, `d` the minimal representative of
`x' − x`. For a union `X` of cubes of a side `(2h + 1)a₀` centred at fine sites, the box lies in `X` iff its fine sites
do (`pairBox_sub_iff`): a point of the box is within `a₀/2` of the fine site obtained by rounding its coordinates, which
lies in the box, and the fine sites of a cube lie within `ha₀` of its centre. A grid map is the translation on the fine
sites of the box (`GridMap.map_ofs`), and it keeps `d` (`GridMap.valMinAbs_sub`); so the box of a pair of sites of `X̂`
lies in `X` iff the box of the image pair lies in `X'`, for unions of cubes whose fine sites correspond
(`pairBox_map_iff`).
* `pairBox_sub_iff`, `twoAbs_lt_iff`, `pairBox_map_iff`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths

variable (S : SeqDom)

/-- **The box of a pair lies in a union of cubes iff its fine sites do.** -/
theorem pairBox_sub_iff {h : ℕ} {C : Set (Tor (ellT S.L S.mT))}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (x x' : Site (SequenceAverages.N0 S))
    (hsm : ∀ ν, -(SequenceAverages.N0 S : ℤ) < 2 * (min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)) ∧
      2 * (max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) ≤ (SequenceAverages.N0 S : ℤ)) :
    pairBox S O hO x x' ⊆ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C ↔
      ∀ p : Site (SequenceAverages.N0 S),
        (∀ ν, min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (p ν - x ν).valMinAbs ∧
          (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) →
        S.ef p ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  constructor
  · intro hsub p hp
    exact hsub (mem_pairBox_of' S hO hp)
  · intro H z hz
    have ha := CoreLean.SequenceAverages.a0_pos S
    simp only [pairBox, mem_setOf_eq] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    -- the rounded coordinates lie in the integer box
    set r : Fin 4 → ℤ := fun ν => ⌊t ν / SequenceAverages.a0 S + 1 / 2⌋ with hr
    have hb : ∀ ν, ((x ν).val : ℤ) + (min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)) ≤ r ν ∧
        r ν ≤ ((x ν).val : ℤ) + (max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) := fun ν => by
      obtain ⟨h1, h2⟩ := ht ν
      have e1 : ((((x ν).val : ℤ) + (min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)) : ℤ) : ℝ) ≤
          t ν / SequenceAverages.a0 S := by
        rw [le_div_iff₀ ha]; push_cast at h1 ⊢; linarith only [h1]
      have e2 : t ν / SequenceAverages.a0 S ≤
          ((((x ν).val : ℤ) + (max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) : ℤ) : ℝ) := by
        rw [div_le_iff₀ ha]; push_cast at h2 ⊢; linarith only [h2]
      simp only [hr]
      constructor
      · exact Int.le_floor.2 (by push_cast at e1 ⊢; linarith only [e1])
      · have : t ν / SequenceAverages.a0 S + 1 / 2 <
            ((((x ν).val : ℤ) + (max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) + 1 : ℤ) : ℝ) := by
          push_cast at e2 ⊢; linarith only [e2]
        have := Int.floor_lt.2 this
        omega
    -- the rounded site
    set p : Site (SequenceAverages.N0 S) := projZ S r with hp
    have hvp : ∀ ν, (p ν - x ν).valMinAbs = r ν - (x ν).val := fun ν => by
      have e : p ν - x ν = ((r ν - (x ν).val : ℤ) : ZMod (SequenceAverages.N0 S)) := by
        simp only [hp, projZ]
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e]
      obtain ⟨b1, b2⟩ := hb ν
      obtain ⟨s1, s2⟩ := hsm ν
      exact Blocks.valMinAbs_intCast (by omega) (by omega)
    have hpX := H p fun ν => by
      rw [hvp ν]
      obtain ⟨b1, b2⟩ := hb ν
      exact ⟨by omega, by omega⟩
    simp only [cubesOf, mem_iUnion] at hpX ⊢
    obtain ⟨c, hc, hpc⟩ := hpX
    refine ⟨c, hc, ?_⟩
    rw [mem_cell] at hpc ⊢
    -- the fine site lies within `h a₀` of the centre
    have hd : ‖S.ef p - c‖ ≤ h * SequenceAverages.a0 S := by
      rw [norm_ef_sub_lat (hC hc)] at hpc ⊢
      have h1 : (Blocks.dinf p (crd S 0 c) : ℝ) < h + 1 := by
        have : (Blocks.dinf p (crd S 0 c) : ℝ) * SequenceAverages.a0 S < (h + 1) * SequenceAverages.a0 S := by
          push_cast at hpc; linarith only [hpc, ha]
        exact lt_of_mul_lt_mul_right this ha.le
      have h2 : Blocks.dinf p (crd S 0 c) ≤ h := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h1)
      have h3 : (Blocks.dinf p (crd S 0 c) : ℝ) ≤ h := by exact_mod_cast h2
      exact mul_le_mul_of_nonneg_right h3 ha.le
    -- the point lies within `a₀/2` of the fine site
    have hz : ‖(fun ν => ((t ν : ℝ) : AddCircle (ellT S.L S.mT))) - S.ef p‖ ≤ SequenceAverages.a0 S / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
      rw [Pi.sub_apply, hp, ef_proj, ← AddCircle.coe_sub]
      refine QuotientAddGroup.norm_mk_le_norm.trans ?_
      rw [Real.norm_eq_abs, abs_le]
      have f1 := Int.floor_le (t ν / SequenceAverages.a0 S + 1 / 2)
      have f2 := Int.lt_floor_add_one (t ν / SequenceAverages.a0 S + 1 / 2)
      have e : SequenceAverages.a0 S = eta S.L S.k := rfl
      have hm : t ν = SequenceAverages.a0 S * (t ν / SequenceAverages.a0 S) := by field_simp
      rw [← e]
      simp only [hr] at f1 f2 ⊢
      have g1 := mul_le_mul_of_nonneg_right f1 ha.le
      have g2 := mul_lt_mul_of_pos_right f2 ha
      constructor <;> linarith only [g1, g2, hm]
    calc ‖(fun ν => ((t ν : ℝ) : AddCircle (ellT S.L S.mT))) - c‖
        = ‖((fun ν => ((t ν : ℝ) : AddCircle (ellT S.L S.mT))) - S.ef p) + (S.ef p - c)‖ := by congr 1; abel
      _ ≤ SequenceAverages.a0 S / 2 + h * SequenceAverages.a0 S := (norm_add_le _ _).trans (add_le_add hz hd)
      _ = ((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S / 2 := by push_cast; ring

/-- `2|a| < N` iff `-N < 2a < N`. -/
lemma twoAbs_lt_iff {a M : ℤ} : 2 * |a| < M ↔ -M < 2 * a ∧ 2 * a < M := by
  rcases abs_cases a with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

/-- **The box of a pair of sites of `X̂` lies in a union of cubes iff the box of the image pair lies in the
corresponding union** (see the module documentation). -/
theorem pairBox_map_iff {T T' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X₀)
    {h : ℕ} {C : Set (Tor (ellT T.L T.mT))} {C' : Set (Tor (ellT T'.L T'.mT))}
    (hC : C ⊆ Lat (ellT T.L T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T))
    (hC' : C' ⊆ Lat (ellT T'.L T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T'))
    (hFX : fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) ⊆ X₀)
    (hFF : τ.map '' fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) =
      fineSet T' (cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C'))
    {O O' : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (hO' : O'.Nonempty)
    (hOO : ∀ ν, O'.inf' hO' (fun o => o (τ.σ ν)) = O.inf' hO (fun o => o ν) ∧
      O'.sup' hO' (fun o => o (τ.σ ν)) = O.sup' hO (fun o => o ν))
    {x x' : Site (SequenceAverages.N0 T)} (hx : x ∈ X₀) (hx' : x' ∈ X₀)
    (hsm : ∀ ν, 2 * |min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)| < (SequenceAverages.N0 T : ℤ) ∧
      2 * |max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)| < (SequenceAverages.N0 T : ℤ) ∧
      2 * |min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)| < (SequenceAverages.N0 T' : ℤ) ∧
      2 * |max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)| < (SequenceAverages.N0 T' : ℤ)) :
    pairBox T' O' hO' (τ.map x) (τ.map x') ⊆ cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C' ↔
      pairBox T O hO x x' ⊆ cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C := by
  have hd : ∀ ν, (τ.map x' (τ.σ ν) - τ.map x (τ.σ ν)).valMinAbs = (x' ν - x ν).valMinAbs := fun ν => τ.valMinAbs_sub hx' hx ν
  -- the offsets of the box are small in both tori
  have hw : ∀ w : Fin 4 → ℤ, (∀ ν, min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ w ν ∧
      w ν ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)) →
      (∀ ν, 2 * |w ν| < (SequenceAverages.N0 T : ℤ)) ∧ (∀ ν, 2 * |w ν| < (SequenceAverages.N0 T' : ℤ)) :=
    fun w hb => ⟨fun ν => by
      obtain ⟨b1, b2⟩ := hb ν
      obtain ⟨s1, s2, -, -⟩ := hsm ν
      rw [twoAbs_lt_iff] at s1 s2 ⊢; omega, fun ν => by
      obtain ⟨b1, b2⟩ := hb ν
      obtain ⟨-, -, s1, s2⟩ := hsm ν
      rw [twoAbs_lt_iff] at s1 s2 ⊢; omega⟩
  rw [pairBox_sub_iff T' hC' hO' (τ.map x) (τ.map x') fun ν' => by
      obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
      rw [hd ν, (hOO ν).1, (hOO ν).2]; obtain ⟨-, -, s1, s2⟩ := hsm ν; rw [twoAbs_lt_iff] at s1 s2; omega,
    pairBox_sub_iff T hC hO x x' fun ν => by
      obtain ⟨s1, s2, -, -⟩ := hsm ν; rw [twoAbs_lt_iff] at s1 s2; omega]
  constructor
  · intro H p hp
    obtain ⟨hwT, hwT'⟩ := hw _ hp
    have hpe := ofs_vma x p
    obtain ⟨w, hwdef⟩ : ∃ w : Fin 4 → ℤ, w = fun ν => (p ν - x ν).valMinAbs := ⟨_, rfl⟩
    have hwT1 : ∀ ν, 2 * |(w ∘ τ.σ.symm) ν| < (SequenceAverages.N0 T' : ℤ) := fun ν => by
      rw [hwdef]; exact hwT' _
    have h1 := H (ofs (τ.map x) (w ∘ τ.σ.symm)) fun ν' => by
      obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
      have e : (w ∘ τ.σ.symm) (τ.σ ν) = (p ν - x ν).valMinAbs :=
        (congrArg w (τ.σ.symm_apply_apply ν)).trans (congrFun hwdef ν)
      rw [hd ν, (hOO ν).1, (hOO ν).2, vma_ofs_sub _ _ hwT1 (τ.σ ν), e]; exact hp ν
    rw [← hwdef] at hpe
    replace hwT : ∀ ν, 2 * |w ν| < (SequenceAverages.N0 T : ℤ) := fun ν => by rw [hwdef]; exact hwT ν
    replace hwT' : ∀ ν, 2 * |w ν| < (SequenceAverages.N0 T' : ℤ) := fun ν => by rw [hwdef]; exact hwT' ν
    have h2 : ofs (τ.map x) (w ∘ τ.σ.symm) ∈
        τ.map '' fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) := by
      rw [hFF]; exact h1
    rw [τ.ofs_mem_image_iff hFX hx hwT hwT', ← hpe] at h2
    exact h2
  · intro H p' hp'
    obtain ⟨w', hw'⟩ : ∃ w' : Fin 4 → ℤ, w' = fun ν => (p' ν - τ.map x ν).valMinAbs := ⟨_, rfl⟩
    have hwσ : (w' ∘ τ.σ) ∘ τ.σ.symm = w' := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have hp1 : ∀ ν, min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (w' ∘ τ.σ) ν ∧
        (w' ∘ τ.σ) ν ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) := fun ν => by
      have h := hp' (τ.σ ν)
      rw [hd ν, (hOO ν).1, (hOO ν).2] at h
      rw [hw']; exact h
    obtain ⟨hwT, hwT'⟩ := hw _ hp1
    have hpe := ofs_vma (τ.map x) p'
    rw [← hw'] at hpe
    have h1 := H (ofs x (w' ∘ τ.σ)) fun ν => by
      rw [vma_ofs_sub _ _ hwT ν]; exact hp1 ν
    have h2 : τ.map (ofs x (w' ∘ τ.σ)) ∈
        fineSet T' (cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C') := by
      rw [← hFF]; exact ⟨_, h1, rfl⟩
    rw [τ.map_ofs hx (hFX h1) hwT hwT', hwσ, ← hpe] at h2
    exact h2

end GridMaps
end CoreLean
