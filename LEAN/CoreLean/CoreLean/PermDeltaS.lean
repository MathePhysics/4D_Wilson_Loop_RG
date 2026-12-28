module

public import CoreLean.GridWalkScalar
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The scalar operator `Δ'_𝖺(𝐔)` under the coordinate permutations

For a sequence of domains `D` of the model lattice its permutation `θ_σD` (`permDom`) has the scales, the block
centres, and the determining set of `D` carried by `θ_σ` (`sc_perm`, `bc_perm`, `mem_detB_perm`). The differences
`D_𝐔`, the averages `Q'` with the transports `W`, and so the scalar form `Φ` are carried
(`DU_perm`, `avgW_perm`, `Phi_perm`); the pairing `⟨f, g⟩` is invariant (`P0_perm`), so that the operator of the form is
carried, `Δ'(θ_*𝐔, θ_*W)θ_*f = θ_*Δ'(𝐔, W)f` (`DeltaS_perm`).
* `pS`, `pCfg`, `pW`, `permDom`, `sc_perm`, `bc_perm`, `mem_detB_perm`, `DU_perm`, `avgW_perm`, `Phi_perm`, `P0_perm`,
  `DeltaS_perm`. -/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PermGrid

open Blocks SmallFieldBlocks SmallFieldDecay DiscretePoincare AverageHolo

variable {N : ℕ} {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin 4))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The permuted function on the sites: `(θ_*f)(y) = f(θ⁻¹y)`. -/
def pS {α : Type*} (f : Site n → α) : Site n → α := fun y => f (permSite σ.symm y)

/-- The permuted configuration: `(θ_*𝐔)_ν(y) = 𝐔_{σ⁻¹ν}(θ⁻¹y)`. -/
def pCfg (U : Config N n) : Config N n := fun ν y => U (σ.symm ν) (permSite σ.symm y)

/-- The permuted transports: `(θ_*W)(y, x) = W(θ⁻¹y, θ⁻¹x)`. -/
def pW (W : Site n → Site n → GLN) : Site n → Site n → GLN :=
  fun y x => W (permSite σ.symm y) (permSite σ.symm x)

omit [NeZero n] in
lemma permSite_symm (x : Site n) : permSite σ.symm (permSite σ x) = x := by
  funext ν; simp [permSite]

omit [NeZero n] in
lemma permSite_symm' (x : Site n) : permSite σ (permSite σ.symm x) = x := by
  funext ν; simp [permSite]

lemma permSite_add_unit (x : Site n) (μ : Fin 4) :
    permSite σ (x + unit n μ) = permSite σ x + unit n (σ μ) := by
  funext ν
  simp only [permSite, Pi.add_apply, unit]
  by_cases h : σ.symm ν = μ
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (by rw [h']; simp))]

omit [NeZero n] in
lemma cen_perm (L j : ℕ) (x : Site n) : cen L j (permSite σ x) = permSite σ (cen L j x) := rfl

omit [NeZero n] in
lemma dinf_perm (x y : Site n) : dinf (permSite σ x) (permSite σ y) = dinf x y := by
  unfold dinf
  refine le_antisymm (Finset.sup_le fun ν _ => ?_) (Finset.sup_le fun μ _ => ?_)
  · exact Finset.le_sup (f := fun ν => cd (x ν - y ν)) (mem_univ (σ.symm ν))
  · have := Finset.le_sup (f := fun ν => cd (permSite σ x ν - permSite σ y ν)) (mem_univ (σ μ))
    simpa [permSite] using this

/-- **The permuted sequence of domains** of the model lattice: `θ_σΩ_j`. -/
def permDom (D : DomSeq n) : DomSeq n where
  L := D.L
  L_odd := D.L_odd
  three_le_L := D.three_le_L
  k := D.k
  mT := D.mT
  one_le_mT := D.one_le_mT
  N_eq := D.N_eq
  Ω j := {x | permSite σ.symm x ∈ D.Ω j}
  Ω_zero := by ext x; simp [D.Ω_zero]
  Ω_succ j x hx := D.Ω_succ j hx
  Ω_top := by ext x; simp [D.Ω_top]
  cells j hj x := by
    show permSite σ.symm x ∈ D.Ω j ↔ permSite σ.symm (cen D.L j x) ∈ D.Ω j
    rw [← cen_perm, ← D.cells j hj]
  RM := D.RM
  sep j h1 h2 x hx x' hx' := by
    have := D.sep j h1 h2 (permSite σ.symm x) hx (permSite σ.symm x') hx'
    rwa [dinf_perm] at this

variable (D : DomSeq n)

lemma mem_permDom (j : ℕ) (x : Site n) : permSite σ x ∈ (permDom σ D).Ω j ↔ x ∈ D.Ω j := by
  show permSite σ.symm (permSite σ x) ∈ D.Ω j ↔ _
  rw [permSite_symm]

/-- **The scales are carried.** -/
lemma sc_perm (x : Site n) : (permDom σ D).sc (permSite σ x) = D.sc x := by
  unfold DomSeq.sc
  congr 1
  funext j
  exact propext (mem_permDom σ D j x)

/-- **The block centres are carried.** -/
lemma bc_perm (x : Site n) : bc (permDom σ D) (permSite σ x) = permSite σ (bc D x) := by
  unfold bc
  rw [sc_perm]
  rfl

/-- **The determining set is carried.** -/
lemma mem_detB_perm (y : Site n) : permSite σ y ∈ detB (permDom σ D) ↔ y ∈ detB D := by
  unfold detB
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨permSite σ.symm x, ?_⟩
    have h := bc_perm σ D (permSite σ.symm x)
    rw [permSite_symm', hx] at h
    have := congrArg (permSite σ.symm) h
    rw [permSite_symm, permSite_symm] at this
    exact this.symm
  · rintro ⟨x, rfl⟩
    exact ⟨permSite σ x, bc_perm σ D x⟩

/-- The permuted offsets of a block: `θ⁻¹φ(θy, o) = φ(y, o ∘ σ)`. -/
lemma phi_perm (j : ℕ) (y : Site n) (o : Fin 4 → ℕ) :
    permSite σ.symm (phi (permDom σ D) j (permSite σ y) o) = phi D j y (fun ν => o (σ ν)) := by
  funext ν
  simp [permSite, phi]
  rfl

/-- **The averages are carried**: `Q'(θ_*W)(θy)(θ_*f) = Q'(W)(y)(f)`. -/
lemma avgW_perm (W : Site n → Site n → GLN) (y : Site n) (f : Site n → Mat) :
    avgW (permDom σ D) (pW σ W) (permSite σ y) (pS σ f) = avgW D W y f := by
  unfold avgW
  rw [sc_perm]
  congr 1
  refine Finset.sum_nbij' (fun o ν => o (σ ν)) (fun o ν => o (σ.symm ν)) ?_ ?_ ?_ ?_ ?_
  · intro o ho
    simp only [DiscretePoincare.box, Fintype.mem_piFinset, mem_range] at ho ⊢
    exact fun ν => ho (σ ν)
  · intro o ho
    simp only [DiscretePoincare.box, Fintype.mem_piFinset, mem_range] at ho ⊢
    exact fun ν => ho (σ.symm ν)
  · intro o _; funext ν; simp
  · intro o _; funext ν; simp
  · intro o _
    show Ad (W (permSite σ.symm (permSite σ y)) (permSite σ.symm (phi (permDom σ D) (D.sc y) (permSite σ y) o)))
        (f (permSite σ.symm (phi (permDom σ D) (D.sc y) (permSite σ y) o))) = _
    rw [phi_perm, permSite_symm]

/-- **The differences are carried**: `D_{θ_*𝐔}(θ_*f)(σμ, θx) = D_𝐔f(μ, x)`. -/
lemma DU_perm (U : Config N n) (f : Site n → Mat) (μ : Fin 4) (x : Site n) :
    DU (pCfg σ U) (pS σ f) (σ μ) (permSite σ x) = DU U f μ x := by
  unfold DU pCfg pS
  rw [← permSite_add_unit, permSite_symm, permSite_symm, Equiv.symm_apply_apply]

/-- **The scalar form is carried.** -/
lemma Phi_perm (U : Config N n) (W : Site n → Site n → GLN) (f g : Site n → Mat) :
    Phi (permDom σ D) (pCfg σ U) (pW σ W) (pS σ f) (pS σ g) = Phi D U W f g := by
  unfold Phi
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv (Equiv.mk (permSite σ.symm) (permSite σ) (permSite_symm' σ) (permSite_symm σ)) _ _
      fun x => ?_
    refine Fintype.sum_equiv σ.symm _ _ fun μ => ?_
    have h1 := DU_perm σ U f (σ.symm μ) (permSite σ.symm x)
    have h2 := DU_perm σ U g (σ.symm μ) (permSite σ.symm x)
    rw [Equiv.apply_symm_apply, permSite_symm'] at h1 h2
    simp only [Equiv.coe_fn_mk]
    rw [h1, h2]
  · refine Finset.sum_nbij' (permSite σ.symm) (permSite σ) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rw [← mem_detB_perm σ D, permSite_symm']
      exact hy
    · intro y hy
      exact (mem_detB_perm σ D y).2 hy
    · intro y _; exact permSite_symm' σ y
    · intro y _; exact permSite_symm σ y
    · intro y _
      have hs : (permDom σ D).sc y = D.sc (permSite σ.symm y) := by
        rw [← sc_perm σ D, permSite_symm']
      have ha1 := avgW_perm σ D W (permSite σ.symm y) f
      have ha2 := avgW_perm σ D W (permSite σ.symm y) g
      rw [permSite_symm'] at ha1 ha2
      show ((SequenceOperators.aseq 1 D.L ((permDom σ D).sc y) * (D.L : ℝ) ^ (2 * (permDom σ D).sc y) : ℝ) : ℂ) *
          ntr (avgW (permDom σ D) (pW σ W) y (pS σ f) * avgW (permDom σ D) (pW σ W) y (pS σ g)) = _
      rw [hs, ha1, ha2]

/-- **The pairing is invariant.** -/
lemma P0_perm (f g : Site n → Mat) : P0 (pS σ f) (pS σ g) = P0 (N := N) (n := n) f g := by
  simp only [P0, SequenceOperators.pairForm0, ConcretePairing.wpair_apply, pS]
  exact Fintype.sum_equiv (Equiv.mk (permSite σ.symm) (permSite σ) (permSite_symm' σ) (permSite_symm σ)) _ _
    fun x => rfl

lemma pS_pS_symm (g : Site n → Mat) : pS σ (pS σ.symm g) = g := by
  funext y; simp only [pS, Equiv.symm_symm, permSite_symm']

/-- **The scalar operator is carried**: `Δ'(θ_*𝐔, θ_*W)(θ_*f) = θ_*Δ'(𝐔, W)f`. -/
theorem DeltaS_perm (U : Config N n) (W : Site n → Site n → GLN) (f : Site n → Mat) :
    DeltaS (permDom σ D) (pCfg σ U) (pW σ W) (pS σ f) = pS σ (DeltaS D U W f) := by
  have key : ∀ g, P0 (DeltaS (permDom σ D) (pCfg σ U) (pW σ W) (pS σ f) - pS σ (DeltaS D U W f)) g = 0 := by
    intro g
    rw [LinearMap.map_sub₂, DeltaS_spec, ← pS_pS_symm σ g, Phi_perm, P0_perm, ← DeltaS_spec, sub_self]
  exact sub_eq_zero.1 (P0_nondeg.1 _ key)

/-- The permutation of the functions on the sites as a linear map. -/
def pSL : (Site n → Mat) →ₗ[ℂ] (Site n → Mat) where
  toFun := pS σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero n] in
lemma pS_symm_pS (g : Site n → Mat) : pS σ.symm (pS σ g) = g := by
  funext y; simp only [pS, Equiv.symm_symm, permSite_symm]

lemma piD_perm (Ω : Set (Site n)) (v : Site n → Mat) :
    piD {y | permSite σ.symm y ∈ Ω} (pS σ v) = pS σ (piD Ω v) := by
  funext y
  simp only [piD, LinearMap.coe_mk, AddHom.coe_mk, pS]
  by_cases h : permSite σ.symm y ∈ Ω
  · rw [Set.indicator_of_mem (show y ∈ {y | permSite σ.symm y ∈ Ω} from h), Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem (show y ∉ {y | permSite σ.symm y ∈ Ω} from h), Set.indicator_of_notMem h]

/-- **The compressed inverses are carried**: `θ_*cinv(Π_Ω, T)g = cinv(Π_{θΩ}, T')(θ_*g)` for operators with
`T'θ_* = θ_*T`. -/
theorem cinv_perm (Ω : Set (Site n)) {Top Top' : Module.End ℂ (Site n → Mat)}
    (hT : ∀ v, Top' (pS σ v) = pS σ (Top v)) (g : Site n → Mat) :
    pS σ (CompressedInverse.cinv (piD Ω) Top g) =
      CompressedInverse.cinv (piD {y | permSite σ.symm y ∈ Ω}) Top' (pS σ g) := by
  have hP : ∀ v : Site n → Mat, piD Ω (piD Ω v) = piD Ω v := fun v => by
    funext x; simp only [piD, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_indicator, Set.inter_self]
  have hP' : ∀ v : Site n → Mat, piD {y | permSite σ.symm y ∈ Ω} (piD {y | permSite σ.symm y ∈ Ω} v) =
      piD {y | permSite σ.symm y ∈ Ω} v := fun v => by
    funext x; simp only [piD, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_indicator, Set.inter_self]
  have hJP : ∀ v : Site n → Mat, pSL σ (piD Ω v) = piD {y | permSite σ.symm y ∈ Ω} (pSL σ v) := fun v =>
    (piD_perm σ Ω v).symm
  have hJT : ∀ v : Site n → Mat, piD {y | permSite σ.symm y ∈ Ω} (Top' (pSL σ (piD Ω v))) =
      pSL σ (piD Ω (Top (piD Ω v))) := fun v => by
    show piD _ (Top' (pS σ (piD Ω v))) = pS σ (piD Ω (Top (piD Ω v)))
    rw [hT, piD_perm]
  have hinj : ∀ u : Site n → Mat, piD Ω u = u → pSL σ u = 0 → u = 0 := fun u _ h => by
    have := congrArg (pS σ.symm) h
    have e1 : pS σ.symm (pSL σ u) = u := pS_symm_pS σ u
    have e0 : pS σ.symm (0 : Site n → Mat) = 0 := rfl
    rwa [e1, e0] at this
  have hsurj : ∀ w : Site n → Mat, piD {y | permSite σ.symm y ∈ Ω} w = w → ∃ u, piD Ω u = u ∧ pSL σ u = w := fun w hw => by
    refine ⟨pS σ.symm w, ?_, pS_pS_symm σ w⟩
    have h := piD_perm σ.symm {y | permSite σ.symm y ∈ Ω} w
    have e : {y | permSite σ.symm.symm y ∈ {y | permSite σ.symm y ∈ Ω}} = Ω := by
      ext y; simp [permSite_symm]
    rw [e, hw] at h
    exact h
  by_cases hK : IsUnit (CompressedInverse.ckern (piD Ω) Top)
  · have hK' := GridMaps.ckern_isUnit_transfer (pSL σ) hP hP' hK hJT hsurj hinj
    exact GridMaps.cinv_intertwine (pSL σ) hP hP' hK hK' hJP hJT g
  · have hK' : ¬ IsUnit (CompressedInverse.ckern (piD {y | permSite σ.symm y ∈ Ω}) Top') := fun h =>
      hK (GridMaps.ckern_isUnit_transfer_rev (pSL σ) hP h hJP hJT hinj)
    rw [GridMaps.cinv_of_not_isUnit hK, GridMaps.cinv_of_not_isUnit hK']
    funext y; rfl

end PermGrid
end CoreLean
