module

public import CoreLean.ParamMonoG
public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.ParameterFamilyNorm
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes

/-!
# The functions with parameters on a separated set of cubes

Let `K` be a set of cubes of `σ` and of the centre which shares no wall with the other cubes of
`Y(σ)`.  On `K` the functions `𝓗°(s; 𝔟)` and `𝓗_𝔧(s; 𝔟)` are those formed with the cubes of `K`
alone, with the empty centre and the parameters one on the cubes of the centre (Core
`prop:parameter-field`(iv)).  So the field at a component depends neither on the centre nor on the
cubes of the other components.  The expansions of `def:term-pieces` use this when they pass from one
domain of the chain to the next (`lem:term-pieces`(i), "by the locality of (ii)").

## Main statements

* `ParameterFamilies.sourceSolution_empty_centre`: the centre is a set of cubes with the parameter
  one.
* `ParameterFamilies.sourceSolution_restrict`, `ParameterFamilies.solution_restrict`: the
  functions on a set of cubes which splits `Y(σ)`.
* `ParameterFamilies.sourceSolution_apply_eq_of_separated`,
  `ParameterFamilies.field_apply_eq_of_separated`: the same with a centre.

## References

* Core `def:parameter-operators`, `prop:parameter-field`(iv), (vii), `def:chain-fields`,
  `lem:term-pieces`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

namespace ParameterFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {A σ K : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

local notation "Torus" => Tor (ellT T.L T.mT)

/-! ### The centre -/

variable (T m n) in
/-- The union of the cells of a set of cubes. -/
def cellsUnion (A : Finset Torus) : Set Torus :=
  ⋃ c ∈ (A : Set Torus), cell (piSide (S := T) m n) c

theorem region_empty : region T m n ∅ A = cellsUnion T m n A := Set.empty_union _

theorem region_cellsUnion :
    region T m n (cellsUnion T m n A) σ = region T m n ∅ (A ∪ σ) := by
  rw [region, region, cellsUnion, Finset.coe_union, Set.biUnion_union, Set.empty_union]

/-- A centre of the lattice lies in the union of the cells of `A` only if it belongs to `A`. -/
theorem mem_of_cell_subset_cellsUnion (E : ParameterFamilies T hG m n κ)
    (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅) {c : Torus}
    (hc : c ∈ paramCubes (S := T) m n ∅)
    {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∈ cell (piSide (S := T) m n) c)
    (hxA : T.ef x ∈ cellsUnion T m n A) : c ∈ A := by
  obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hxA
  rw [cell_unique E.le_top hc.1 (hA hd).1 hx hxd]
  exact hd

/-- **The parameter of a walk reads the centre as cubes with the parameter one** (Core
`eq:parameter-operator`). -/
theorem walkParam_empty_centre (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅)
    (hs : ∀ c ∈ A, s c = 1) (ω : RWalk E.hD E.RW) :
    walkParam m n ∅ (extendParam (A ∪ σ) fun c ↦ s c) ω =
      walkParam m n (cellsUnion T m n A) (extendParam σ fun c ↦ s c) ω := by
  classical
  unfold walkParam
  rw [finprod_mem_def, finprod_mem_def]
  refine finprod_congr fun c ↦ ?_
  simp only [Set.mulIndicator_apply, Set.mem_ofPred_eq]
  by_cases hc : c ∈ paramCubes (S := T) m n ∅ ∧
      ∃ x ∈ ω.X, T.ef x ∈ cell (piSide (S := T) m n) c
  swap
  · rw [ite_eq_right hc, ite_eq_right fun h ↦
      hc ⟨⟨h.1.1, fun h' ↦ h.1.2 (h'.trans (Set.empty_subset _))⟩, h.2⟩]
  rw [ite_eq_left hc]
  obtain ⟨hcL, x, hx, hxc⟩ := hc
  by_cases hcA : c ∈ A
  · rw [ite_eq_right fun h ↦ h.1.2 fun y hy ↦ Set.mem_iUnion₂.2 ⟨c, hcA, hy⟩, extendParam]
    exact (dite_eq_left (mem_union_left _ hcA)).trans (hs c hcA)
  · rw [ite_eq_left ⟨⟨hcL.1, fun h ↦
      hcA (mem_of_cell_subset_cellsUnion E hA hcL hxc (h hxc))⟩, x, hx, hxc⟩]
    unfold extendParam
    by_cases hcσ : c ∈ σ
    · rw [dite_eq_left hcσ, dite_eq_left (mem_union_right _ hcσ)]
    · rw [dite_eq_right hcσ, dite_eq_right (by simp [hcA, hcσ])]

theorem zSigma_empty_centre :
    ZSigma E.hD m n ∅ (A ∪ σ : Finset Torus) = ZSigma E.hD m n (cellsUnion T m n A) σ := by
  have h : YSigma (S := T) m n ∅ ((A ∪ σ : Finset Torus) : Set Torus) =
      YSigma (S := T) m n (cellsUnion T m n A) (σ : Set Torus) := by
    rw [ySigma_eq, ySigma_eq, region_cellsUnion]
  unfold ZSigma
  rw [h]

private theorem ops_congr {Z : Set Torus} {Yc Yc' : Set Torus} {t t' : Torus → ℂ}
    (h : ∀ ω : RWalk E.hD E.RW, walkParam m n Yc t ω = walkParam m n Yc' t' ω) :
    paramTripleOps hG Z m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t Φ =
      paramTripleOps hG Z m n Yc' E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t' Φ := by
  have hH : opParam m n Yc E.ωH E.KH t Φ = opParam m n Yc' E.ωH E.KH t' Φ := by
    unfold opParam
    simp only [h]
  have h₀ : opParam m n Yc E.ω₀ E.K₀ t Φ = opParam m n Yc' E.ω₀ E.K₀ t' Φ := by
    unfold opParam
    simp only [h]
  have hT : opParam m n Yc E.ωT E.KT t Φ = opParam m n Yc' E.ωT E.KT t' Φ := by
    unfold opParam
    simp only [h]
  unfold paramTripleOps
  rw [hH, h₀, hT]

private theorem fun_congr {Z Z' : Set Torus} (hZ : Z = Z') {Yc Yc' : Set Torus}
    {t t' : Torus → ℂ}
    (h : ∀ ω : RWalk E.hD E.RW, walkParam m n Yc t ω = walkParam m n Yc' t' ω) :
    let op := paramTripleOps hG Z m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t Φ
    let op' := paramTripleOps hG Z' m n Yc' E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t' Φ
    (op.green (retainedTripleCompress hG Z 𝔧)).val =
        (op'.green (retainedTripleCompress hG Z' 𝔧)).val ∧
      (tripleSolCan hG Z Φ.U (Φ.K, Φ.ψ, Φ.p) op E.a₃ E.a₅ (rowsOf Z 𝔟)
          (op.green (retainedTripleCompress hG Z 𝔧))).val =
        (tripleSolCan hG Z' Φ.U (Φ.K, Φ.ψ, Φ.p) op' E.a₃ E.a₅ (rowsOf Z' 𝔟)
          (op'.green (retainedTripleCompress hG Z' 𝔧))).val := by
  subst hZ
  intro op op'
  have he : op = op' := ops_congr h
  rw [he]
  exact ⟨rfl, rfl⟩

/-- **The centre is a set of cubes with the parameter one** (Core `def:parameter-operators`(i),
"the union of `σ` and of the centre"): the source term is the same. -/
theorem force_empty_centre (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅)
    (hs : ∀ c ∈ A, s c = 1) :
    (E.force ∅ (A ∪ σ) s Φ 𝔧).val = (E.force (cellsUnion T m n A) σ s Φ 𝔧).val :=
  (fun_congr (𝔟 := 0) zSigma_empty_centre (walkParam_empty_centre hA hs)).1

/-- **The centre is a set of cubes with the parameter one**: the function is the same. -/
theorem sourceSolution_empty_centre (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅)
    (hs : ∀ c ∈ A, s c = 1) :
    (E.sourceSolution ∅ (A ∪ σ) s Φ 𝔧 𝔟).val =
      (E.sourceSolution (cellsUnion T m n A) σ s Φ 𝔧 𝔟).val :=
  (fun_congr zSigma_empty_centre (walkParam_empty_centre hA hs)).2

theorem IsDefinedAt.empty_centre (hκ : 0 < κ)
    (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅) (hs : ∀ c ∈ A, s c = 1)
    (h : E.IsDefinedAt (cellsUnion T m n A) σ s Φ) : E.IsDefinedAt ∅ (A ∪ σ) s Φ where
  cells := by
    rw [Finset.coe_union]
    exact Set.union_subset hA fun c hc ↦
      ⟨(h.cells hc).1, fun h' ↦ (h.cells hc).2 (h'.trans (Set.empty_subset _))⟩
  norm_lt c hc := by
    rcases mem_union.1 hc with hc | hc
    · rw [hs c hc, norm_one]
      exact Real.one_lt_exp_iff.2 hκ
    · exact h.norm_lt c hc
  lie := h.lie
  skew := h.skew
  adm := by
    rw [ySigma_eq, ← region_cellsUnion, ← ySigma_eq]
    exact h.adm

/-! ### Fewer cubes -/

theorem IsDefinedAt.mono (hK : K ⊆ σ) (h : E.IsDefinedAt ∅ σ s Φ) : E.IsDefinedAt ∅ K s Φ where
  cells := (Finset.coe_subset.2 hK).trans h.cells
  norm_lt c hc := h.norm_lt c (hK hc)
  lie := h.lie
  skew := h.skew
  adm := h.adm.mono (YSigma_mono (Finset.coe_subset.2 hK))

theorem IsDefinedAt.congr {s' : Torus → ℂ} (h : E.IsDefinedAt ∅ σ s Φ)
    (hs : ∀ c ∈ σ, ‖s' c‖ < Real.exp κ) : E.IsDefinedAt ∅ σ s' Φ where
  cells := h.cells
  norm_lt := hs
  lie := h.lie
  skew := h.skew
  adm := h.adm

/-- `K` splits `Y(σ)`, if it shares no wall with the other cubes (Core `prop:parameter-field`(iv),
"a connected component"). -/
theorem splitBy_of_stepIn (E : ParameterFamilies T hG m n κ) (hK : K ⊆ σ)
    (hσ : (σ : Set Torus) ⊆ paramCubes (S := T) m n ∅)
    (hsep : ∀ c ∈ K, ∀ d, StepIn (ellT T.L T.mT) (piSide (S := T) m n) (σ : Set Torus) c d →
      d ∈ K) :
    SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ (σ : Set Torus))
      (YSigma (S := T) m n ∅ (K : Set Torus)) := by
  have hσL : (σ : Set Torus) ⊆ Lat (ellT T.L T.mT) (piSide (S := T) m n) := fun c hc ↦ (hσ hc).1
  have hu : (K : Set Torus) ∪ σ = σ := Set.union_eq_self_of_subset_left (Finset.coe_subset.2 hK)
  have hr : reachCells (S := T) m n (K : Set Torus) σ = K := by
    unfold reachCells
    rw [hu]
    refine Set.Subset.antisymm ?_ fun c hc ↦ ⟨c, hc, .refl⟩
    rintro c ⟨d, hd, hp⟩
    induction hp with
    | refl => exact hd
    | @tail u v _ huv ih => exact hsep u ih v huv
  have h := splitBy_reach (hD := E.hD) (RW := E.RW) E.le_top
    ((Finset.coe_subset.2 hK).trans hσL) hσL (Yc := cellsUnion T m n K) rfl
  unfold Y0Set at h
  rw [hr] at h
  have hY : YSigma (S := T) m n (cellsUnion T m n K) (σ : Set Torus) =
      YSigma (S := T) m n ∅ (σ : Set Torus) := by
    rw [ySigma_eq, ySigma_eq, region_cellsUnion, Finset.union_eq_right.2 hK]
  rw [hY] at h
  rw [ySigma_eq (T := T) ∅ K, region_empty]
  exact h

private theorem formP_region (B : retainedTripleFineSpace hG (ZSigma E.hD m n ∅ (K : Set Torus))) :
    formP (region T m n ∅ K) B.val = B.val := by
  funext μ x
  unfold formP
  split
  · rfl
  · next h => exact (apply_eq_zero_of_notMem_region B h μ).symm

private theorem exists_finT_eq (hK : K ⊆ σ) : ∃ K' : Finset σ, finT K' = K := by
  classical
  refine ⟨univ.filter fun c ↦ c.val ∈ K, Finset.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · exact (Finset.mem_filter.1 ((mem_finT _ ⟨c, finT_sub _ hc⟩).1 hc)).2
  · exact (mem_finT _ ⟨c, hK hc⟩).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)

/-- **The source term on a separated set of cubes** (Core `prop:parameter-field`(iv)): the
restriction of `G̃(s)𝔧` to `K` is the source term formed with `K`. -/
theorem force_restrict (h : E.IsDefinedAt ∅ σ s Φ) (hK : K ⊆ σ)
    (hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ (σ : Set Torus))
      (YSigma (S := T) m n ∅ (K : Set Torus))) :
    formP (region T m n ∅ K) (E.force ∅ σ s Φ 𝔧).val = (E.force ∅ K s Φ 𝔧).val := by
  obtain ⟨K', rfl⟩ := exists_finT_eq hK
  have hadm := h.adm
  rw [← Quad.move_zero_eq Φ] at hadm
  have h' := (E.splitSrc ∅ σ h.cells Φ.U _ h.lie h.skew hadm K' (fun c ↦ s c)
    (fun c ↦ h.norm_lt c c.prop) (region T m n ∅ (finT K')) (Or.inl ⟨rfl, fun _ _ ↦ Set.disjoint_empty _, hsplit⟩) 0 𝔧).1
  rw [Quad.move_zero_eq] at h'
  exact h'

/-- **Small data and a small source are small on a separated set of cubes.** -/
theorem IsSmallSource.restrict {a : ℝ} (ha : 0 ≤ a) (h : E.IsDefinedAt ∅ σ s Φ) (hK : K ⊆ σ)
    (hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ (σ : Set Torus))
      (YSigma (S := T) m n ∅ (K : Set Torus)))
    (h𝔟 : E.IsSmallSource ∅ σ s Φ a 𝔧 𝔟) : E.IsSmallSource ∅ K s Φ a 𝔧 𝔟 := by
  have hZ := ZSigma_mono (hD := E.hD) (m := m) (n := n) (Yc := ∅) (Finset.coe_subset.2 hK)
  refine ⟨fun c hc ↦ h𝔟.mem c (hZ hc), le_trans ?_ h𝔟.le⟩
  refine mul_le_mul_of_nonneg_left (add_le_add (layerNorm_rowRes_le hZ (rowsOf _ 𝔟)) ?_)
    (mul_nonneg ha (Real.exp_pos _).le)
  rw [← force_restrict h hK hsplit]
  exact landauFieldNorm_formP_le (hD := E.hD) (RW := E.RW) (by rwa [ySigma_eq (T := T) ∅ K] at hsplit)
    (fun _ _ _ _ ↦ rfl) _

/-- **The function `𝓗_𝔧(s; 𝔟)` on a separated set of cubes** (Core `prop:parameter-field`(iv),
(vii)): its restriction to `K` is the function formed with `K`. -/
theorem sourceSolution_restrict (h : E.IsDefinedAt ∅ σ s Φ) (hK : K ⊆ σ)
    (hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ (σ : Set Torus))
      (YSigma (S := T) m n ∅ (K : Set Torus)))
    (h𝔟 : E.IsSmallSource ∅ σ s Φ 1 𝔧 𝔟) :
    formP (region T m n ∅ K) (E.sourceSolution ∅ σ s Φ 𝔧 𝔟).val =
      (E.sourceSolution ∅ K s Φ 𝔧 𝔟).val := by
  have h𝔟' := h𝔟.restrict zero_le_one h hK hsplit
  obtain ⟨K', rfl⟩ := exists_finT_eq hK
  have hadm := h.adm
  rw [← Quad.move_zero_eq Φ] at hadm
  have h' := (E.splitSrc ∅ σ h.cells Φ.U _ h.lie h.skew hadm K' (fun c ↦ s c)
    (fun c ↦ h.norm_lt c c.prop) (region T m n ∅ (finT K')) (Or.inl ⟨rfl, fun _ _ ↦ Set.disjoint_empty _, hsplit⟩) 𝔟 𝔧).2
  rw [Quad.move_zero_eq] at h'
  have hle := h𝔟.le
  rw [one_mul] at hle
  refine h' h𝔟.mem hle (le_trans ?_ h𝔟'.le)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)) (Real.exp_pos _).le

open Classical in
/-- **The function `𝓗(s; 𝔟)` on a separated set of cubes** (Core `prop:parameter-field`(iv)): its
restriction to `K` is the function formed with `K`. -/
theorem solution_restrict (h : E.IsDefinedAt ∅ σ s Φ) (hK : K ⊆ σ)
    (hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ (σ : Set Torus))
      (YSigma (S := T) m n ∅ (K : Set Torus)))
    (h𝔟 : E.IsSmallData ∅ σ 1 𝔟) :
    formP (region T m n ∅ K) (E.solution ∅ σ s Φ 𝔟).val = (E.solution ∅ K s Φ 𝔟).val := by
  obtain ⟨K', rfl⟩ := exists_finT_eq hK
  have hadm := h.adm
  rw [← Quad.move_zero_eq Φ] at hadm
  -- the parameters which are `s` on `K` and zero on the other cubes
  set q₁ : σ → ℂ := fun c ↦ if c ∈ K' then s c else 0 with hq₁
  have hq₁n (c : σ) : ‖q₁ c‖ < Real.exp κ := by
    simp only [hq₁]
    split_ifs
    · exact h.norm_lt c c.prop
    · rw [norm_zero]
      exact Real.exp_pos _
  have hle : Real.exp (112 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n ∅ σ) (fun _ ↦ 1)
      (rowsOf _ 𝔟) ≤ E.c₁₂ := by simpa using h𝔟.le
  have h₁ := (E.pf ∅ σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew hadm
    fun c ↦ h.norm_lt c c.prop).2.2.2.1 (region T m n ∅ (finT K')) Φ.U q₁ _ h.lie h.skew hadm
    hq₁n hsplit ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
    (rowsOf _ 𝔟) (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟.mem _ c.prop) hle hle rfl
  swap
  · rintro c hc ⟨x, hxC, hxc⟩
    rw [region, Set.empty_union] at hxC
    obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hxC
    have hdσ := finT_sub K' hd
    obtain rfl := cell_unique E.le_top hc.1 (h.cells hdσ).1 hxc hxd
    unfold extendParam
    rw [dite_eq_left hdσ, dite_eq_left hdσ]
    exact (ite_eq_left ((mem_finT K' ⟨c, hdσ⟩).1 hd)).symm
  -- the data cut to `Z(σ)`
  set 𝔟₀ : LBond T → Matrix (Fin N) (Fin N) ℂ :=
    fun c ↦ if c.1.2.1 ∈ ZSigma E.hD m n ∅ σ then 𝔟 c else 0 with h𝔟₀
  have hrows {Z : Set Torus} (hZ : Z ⊆ ZSigma E.hD m n ∅ σ) : rowsOf Z 𝔟₀ = rowsOf Z 𝔟 :=
    funext fun c ↦ ite_eq_left (hZ c.prop)
  have h₂ := E.mono ∅ σ h.cells Φ.U _ h.lie h.skew hadm 𝔟₀ (fun c ↦ ?_) (fun σ' hσ' ↦ ?_) K' q₁
    hq₁n fun c hc ↦ ite_eq_right hc
  · rw [hrows subset_rfl, hrows (ZSigma_mono (Finset.coe_subset.2 (finT_sub K')))] at h₂
    have hq : (fun c : finT K' ↦ q₁ ⟨c.val, finT_sub K' c.prop⟩) = fun c : finT K' ↦ s c :=
      funext fun c ↦ ite_eq_left ((mem_finT K' _).1 c.prop)
    rw [hq] at h₂
    rw [Quad.move_zero_eq] at h₁ h₂
    refine h₁.symm.trans ((congrArg (formP _) h₂).trans ?_)
    exact formP_region _
  · simp only [h𝔟₀]
    split_ifs with hc
    · exact h𝔟.mem c hc
    · exact (G.lieCSubmodule hG).zero_mem
  · have hZ := ZSigma_mono (hD := E.hD) (m := m) (n := n) (Yc := ∅) (Finset.coe_subset.2 hσ')
    rw [hrows hZ]
    exact (mul_le_mul_of_nonneg_left (layerNorm_rowRes_le hZ (rowsOf _ 𝔟))
      (Real.exp_pos _).le).trans hle

/-! ### The functions with a centre -/

variable {Yc : Set (Tor (ellT T.L T.mT))} {s' : Tor (ellT T.L T.mT) → ℂ}

/-- The functions read the parameters on `σ` only. -/
theorem sourceSolution_congr_parameters (hs : ∀ c ∈ σ, s c = s' c) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s' Φ 𝔧 𝔟 := by
  simp only [sourceSolution, force, operators, extendParam_congr hs]

private theorem IsSmallData.empty_centre {a : ℝ}
    (h : E.IsSmallData (cellsUnion T m n A) σ a 𝔟) : E.IsSmallData ∅ (A ∪ σ) a 𝔟 := by
  have hZ := zSigma_empty_centre (E := E) (A := A) (σ := σ)
  constructor
  · rw [hZ]
    exact h.mem
  · rw [hZ]
    exact h.le

private theorem IsSmallSource.empty_centre {a : ℝ}
    (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅) (hs1 : ∀ c ∈ A, s' c = 1)
    (hss : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallSource (cellsUnion T m n A) σ s Φ a 𝔧 𝔟) :
    E.IsSmallSource ∅ (A ∪ σ) s' Φ a 𝔧 𝔟 := by
  have hf : E.force (cellsUnion T m n A) σ s Φ 𝔧 = E.force (cellsUnion T m n A) σ s' Φ 𝔧 := by
    simp only [force, operators, extendParam_congr hss]
  have hle := h𝔟.le
  rw [hf, ← force_empty_centre hA hs1] at hle
  constructor
  · rw [zSigma_empty_centre]
    exact h𝔟.mem
  · have hn : retainedTripleSetLayerNorm (ZSigma E.hD m n ∅ (A ∪ σ : Finset Torus)) (fun _ ↦ 1)
        (rowsOf _ 𝔟) = retainedTripleSetLayerNorm (ZSigma E.hD m n (cellsUnion T m n A) σ)
          (fun _ ↦ 1) (rowsOf _ 𝔟) := by rw [zSigma_empty_centre]
    rw [hn]
    exact hle

/-- **The function `𝓗_𝔧(s; 𝔟)` on a separated set `K` of cubes of `Y(σ)`** (Core
`prop:parameter-field`(iv), (vii), `def:chain-fields`): it is the function formed with the cubes of
`K` alone, with the parameter one on the cubes of the centre, and the data and the source are small
for this function too.  Here `A` is the set of the cubes of the centre, and `s'` are the parameters
`s`, continued by one to `A`. -/
theorem sourceSolution_apply_eq_of_separated (hκ : 0 < κ) (hYc : Yc = cellsUnion T m n A)
    (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅) (hs1 : ∀ c ∈ A, s' c = 1)
    (hss : ∀ c ∈ σ, s c = s' c) (h : E.IsDefinedAt Yc σ s Φ) (hK : K ⊆ A ∪ σ)
    (hsep : ∀ c ∈ K, ∀ d, StepIn (ellT T.L T.mT) (piSide (S := T) m n)
      ((A ∪ σ : Finset Torus) : Set Torus) c d → d ∈ K) {a : ℝ} (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟) :
    E.IsSmallSource ∅ K s' Φ a 𝔧 𝔟 ∧
      ∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ region T m n ∅ K → ∀ μ,
        (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val μ x = (E.sourceSolution ∅ K s' Φ 𝔧 𝔟).val μ x := by
  subst hYc
  have h₀ : E.IsDefinedAt (cellsUnion T m n A) σ s' Φ :=
    ⟨h.cells, fun c hc ↦ hss c hc ▸ h.norm_lt c hc, h.lie, h.skew, h.adm⟩
  have h₁ := h₀.empty_centre hκ hA hs1
  have hsplit := splitBy_of_stepIn E hK h₁.cells hsep
  have hsmall := h𝔟.empty_centre hA hs1 hss
  refine ⟨hsmall.restrict (zero_le_one.trans ha) h₁ hK hsplit, fun x hx μ ↦ ?_⟩
  rw [sourceSolution_congr_parameters hss, ← sourceSolution_empty_centre hA hs1,
    ← sourceSolution_restrict h₁ hK hsplit ⟨hsmall.mem, le_trans ?_ hsmall.le⟩]
  · exact (ite_eq_left hx).symm
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
      (add_nonneg (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)
        (landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _))

/-- **The field `𝓗°(s; 𝔟)` on a separated set `K` of cubes of `Y(σ)`** (Core
`prop:parameter-field`(iv), `def:chain-fields`): it is the field formed with the cubes of `K` alone,
with the parameter one on the cubes of the centre, and the data are small for this field too. -/
theorem field_apply_eq_of_separated (hκ : 0 < κ) (hYc : Yc = cellsUnion T m n A)
    (hA : (A : Set Torus) ⊆ paramCubes (S := T) m n ∅) (hs1 : ∀ c ∈ A, s' c = 1)
    (hss : ∀ c ∈ σ, s c = s' c) (h : E.IsDefinedAt Yc σ s Φ) (hK : K ⊆ A ∪ σ)
    (hsep : ∀ c ∈ K, ∀ d, StepIn (ellT T.L T.mT) (piSide (S := T) m n)
      ((A ∪ σ : Finset Torus) : Set Torus) c d → d ∈ K) {a : ℝ} (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallData Yc σ a 𝔟) :
    E.IsSmallData ∅ K a 𝔟 ∧
      ∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ region T m n ∅ K → ∀ μ,
        E.field Yc σ s Φ 𝔟 μ x = E.field ∅ K s' Φ 𝔟 μ x := by
  subst hYc
  have h₀ : E.IsDefinedAt (cellsUnion T m n A) σ s' Φ :=
    ⟨h.cells, fun c hc ↦ hss c hc ▸ h.norm_lt c hc, h.lie, h.skew, h.adm⟩
  have h₁ := h₀.empty_centre hκ hA hs1
  have hZ := ZSigma_mono (hD := E.hD) (m := m) (n := n) (Yc := ∅) (Finset.coe_subset.2 hK)
  have h₂ := h𝔟.empty_centre
  have h𝔟₁ : E.IsSmallData (cellsUnion T m n A) σ 1 𝔟 := ⟨h𝔟.mem, le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
      (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)) h𝔟.le⟩
  refine ⟨⟨fun c hc ↦ h₂.mem c (hZ hc), (mul_le_mul_of_nonneg_left
    (layerNorm_rowRes_le hZ (rowsOf _ 𝔟)) (mul_nonneg (zero_le_one.trans ha)
      (Real.exp_pos _).le)).trans h₂.le⟩, fun x hx μ ↦ ?_⟩
  have key {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}
      (h𝔟 : E.IsSmallData (cellsUnion T m n A) σ 1 𝔟) :
      (E.solution (cellsUnion T m n A) σ s Φ 𝔟).val μ x = (E.solution ∅ K s' Φ 𝔟).val μ x := by
    rw [solution, sourceSolution_congr_parameters hss, ← sourceSolution_empty_centre hA hs1,
      ← solution_restrict h₁ hK (splitBy_of_stepIn E hK h₁.cells hsep) h𝔟.empty_centre]
    exact (ite_eq_left hx).symm
  rw [field, field, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, key h𝔟₁,
    key (h𝔟₁.zero zero_le_one)]

end ParameterFamilies

end CoreLean.WilsonLoop

end
