module

public import CoreLean.LATermPerm

@[expose] public section

/-! # The terms of two parameter expansions related by a bijection of the cells

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the expansions `eq:constituent-expansion` are
formed from the values of the functions `f_𝔠(s)`". Let `g` be a function of the parameters `ι` which depends on those of
`σ ⊆ ι` only (`g = h ∘ ρ_σ`), `g'` one of the parameters `ι'` which depends on those of `σ''` only, and `e : σ ≃ σ''`
with `h'(v ∘ e⁻¹) = h(v)` on the open polydisc of a radius `R > 1`, where `h` and `h'` are analytic. Then the terms at
`σ` and `σ''` at `s = 0`, over lists of all the parameters in any orders, agree (`term_transport`): the terms are those
of `h`, `h'` over the lists of `σ`, `σ''` (`term_restrict`), these lists are carried by `e` up to order (`term_perm`), and
the reindexing does not change the term (`term_reindex`).
* `openPoly`, `isOpen_openPoly`, `term_transport`. -/

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace CoreLean
namespace ParamExp

/-- **The open polydisc** of the radius `R`. -/
def openPoly {κ : Type*} (R : ℝ) : Set (κ → ℂ) := {v | ∀ i, ‖v i‖ < R}

lemma isOpen_openPoly {κ : Type*} [Finite κ] (R : ℝ) : IsOpen (openPoly (κ := κ) R) := by
  have : openPoly (κ := κ) R = ⋂ i, (fun v : κ → ℂ => ‖v i‖) ⁻¹' Iio R := by
    ext v; simp [openPoly]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage ((continuous_apply i).norm)

lemma openPoly_update {κ : Type*} [DecidableEq κ] {R : ℝ} (hR : 1 < R) {v : κ → ℂ} (hv : v ∈ openPoly R) (i : κ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Function.update v i z ∈ openPoly R := fun j => by
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; linarith
  · rw [Function.update_of_ne hj]; exact hv j

lemma poly_one_sub_openPoly {κ : Type*} {R : ℝ} (hR : 1 < R) : Poly (fun _ : κ => (1 : ℝ)) ⊆ openPoly R :=
  fun v hv i => lt_of_le_of_lt (hv i) hR

lemma openPoly_update_unit {κ : Type*} [DecidableEq κ] {R : ℝ} (hR : 1 < R) {v : κ → ℂ} (hv : v ∈ openPoly R)
    (i : κ) (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : Function.update v i (t : ℂ) ∈ openPoly R := by
  refine openPoly_update hR hv i ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2

lemma zero_mem_openPoly {κ : Type*} {R : ℝ} (hR : 1 < R) : (0 : κ → ℂ) ∈ openPoly R := fun i => by
  simp only [Pi.zero_apply, norm_zero]; linarith

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E]

/-- A list of all the elements of a type, without repetitions, restricted to `σ`. -/
lemma listS_perm (σ : Finset ι) {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) {l' : List σ} (hl' : l'.Nodup)
    (hall' : ∀ i, i ∈ l') : (listS σ l).Perm l' := by
  refine (List.perm_ext_iff_of_nodup ?_ hl').2 fun i => ⟨fun _ => hall' i, fun _ => ?_⟩
  · unfold listS
    refine List.Nodup.filterMap ?_ hl
    intro a a' b hb hb'
    by_cases ha : a ∈ σ
    · by_cases ha' : a' ∈ σ
      · simp only [ha, ha', dite_true, Option.mem_def, Option.some.injEq] at hb hb'
        exact congrArg Subtype.val (hb.trans hb'.symm)
      · simp [ha'] at hb'
    · simp [ha] at hb
  · unfold listS
    refine List.mem_filterMap.2 ⟨i.1, hall i.1, ?_⟩
    simp

/-- **The terms of two expansions related by a bijection of the cells agree at `0`** (see the module
documentation). -/
theorem term_transport {R : ℝ} (hR : 1 < R) (σ : Finset ι) (σ'' : Finset ι') (e : σ ≃ σ'')
    {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) {l' : List ι'} (hl' : l'.Nodup) (hall' : ∀ i, i ∈ l')
    {h : (σ → ℂ) → E} {h' : (σ'' → ℂ) → E} (han : ∀ v ∈ openPoly R, AnalyticAt ℂ h v)
    (han' : ∀ v ∈ openPoly R, AnalyticAt ℂ h' v) (hrel : ∀ v ∈ openPoly R, h' (v ∘ e.symm) = h v) :
    term l' σ'' (h' ∘ restrSig σ'') 0 = term l σ (h ∘ restrSig σ) 0 := by
  have hupd0 : ∀ v ∈ openPoly (κ := σ) R, ∀ i : σ, Function.update v i (0 : ℂ) ∈ openPoly R :=
    fun v hv i => openPoly_update hR hv i (by simp)
  have h0 : restrSig σ (0 : ι → ℂ) = 0 := map_zero _
  have h0' : restrSig σ'' (0 : ι' → ℂ) = 0 := map_zero _
  -- reduce both terms to the parameters of `σ`, `σ''`
  rw [term_restrict σ'' (isOpen_openPoly R) (fun v hv i t ht => openPoly_update_unit hR hv i t ht) l' han'
      (by rw [h0']; exact zero_mem_openPoly hR),
    term_restrict σ (isOpen_openPoly R) (fun v hv i t ht => openPoly_update_unit hR hv i t ht) l han
      (by rw [h0]; exact zero_mem_openPoly hR), h0, h0']
  -- carry the list of `σ` to `σ''` and compare with that of `σ''`
  have hre := term_reindex e (isOpen_openPoly R) (fun v hv i t ht => openPoly_update_unit hR hv i t ht) hupd0 (listS σ l)
    Finset.univ hrel (zero_mem_openPoly hR)
  rw [Finset.map_univ_equiv] at hre
  have hz : (0 : σ → ℂ) ∘ e.symm = 0 := rfl
  rw [hz] at hre
  rw [← hre]
  have hnod : ((listS σ l).map e).Nodup := by
    refine List.Nodup.map e.injective ?_
    exact (listS_perm σ hl hall (Finset.univ.nodup_toList) (fun i => Finset.mem_toList.2 (Finset.mem_univ i))).nodup_iff.2
      Finset.univ.nodup_toList
  have hp : (listS σ'' l').Perm ((listS σ l).map e) :=
    listS_perm σ'' hl' hall' hnod fun i => List.mem_map.2 ⟨e.symm i,
      (listS_perm σ hl hall (Finset.univ.nodup_toList) (fun j => Finset.mem_toList.2 (Finset.mem_univ j))).symm.subset
        (Finset.mem_toList.2 (Finset.mem_univ _)), e.apply_symm_apply i⟩
  have hnod'' : (listS σ'' l').Nodup := hp.nodup_iff.2 hnod
  exact term_perm (ρ := fun _ => (1 : ℝ)) (fun _ => le_rfl) Finset.univ hp hnod''
    (fun v hv => han' v (poly_one_sub_openPoly hR hv)) (fun i => by simp)

end ParamExp
end CoreLean
