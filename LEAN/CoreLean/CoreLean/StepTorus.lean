/-
The identity of `thm:small-field-step`(iii) (BALABAN_CORE.tex, `eq:step-torus-identity`): in a step whose region `Λ` is the
torus, the exponential of the sum of the new terms at the background is the product of the constant, of the Jacobian
determinants, of the Gaussian integral, and of the fluctuation integral.

* `locDomain_sum`: the domains of `𝐃_j` which contain a point are the unions of the connected sets of cubes;
* `sum_newE`: `Σ_z𝐄^{(n+1)}(U, z) = Σ_W(𝖤 + 𝖤^d + 𝖹)(W; (U, J(U))|_W)`, the sum over the polymers;
* `PairTerms.Setting.cen_union`, `sum_polymers`: the polymers of `π_{n+1}` as sets of centres and as sets of indices;
* `gauss_log`: `lem:determinant-polymers`(iii) in the coordinates of the bonds;
* `FluctStep.Ed_bg`, `FluctStep.sum_Ed`: the determinant; `FluctStep.detLq`, `FluctStep.exp_zc`, `FluctStep.sum_Zd`: the
  Jacobian of the averages;
* `torus_identity`: the theorem.
-/
module

public import CoreLean.DetIII
public import CoreLean.StepNewTermsGrid

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkFamilies PartitionUnity RetainedSmallField WalkBridge

/-- The centres of the cubes in the union of the cubes with the centres `C` are `C`. -/
lemma Setting.cen_union (P : Setting) {C : Finset (Tor (ellT P.S.L P.S.mT))}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT P.S.L P.S.mT) P.side) : P.cen (⋃ c ∈ C, cell P.side c) = C := by
  ext c
  rw [P.mem_cen]
  refine ⟨fun ⟨hc, h⟩ => ?_, fun hc => ⟨hC c hc, fun z hz => mem_iUnion₂.2 ⟨c, hc, hz⟩⟩⟩
  -- the centre of a cube is a point of the fine lattice
  have hcc : c ∈ cell P.side c := by
    rw [mem_cell, sub_self, norm_zero]
    exact div_nonneg (piSide_pos (S := P.T) P.m P.n).le zero_le_two
  obtain ⟨c', hc', hcc'⟩ := mem_iUnion₂.1 (h hcc)
  have hK : 0 < 2 * P.T.L ^ (P.T.mT + P.T.k - (P.m + P.n)) := by have := P.T.Lpos; positivity
  by_contra hne
  have h1 := (cells_inter (piSide_pos P.m P.n) hK (RetainedSmallField.ellT_eq_gridSide P.T P.hmn) hc (hC c' hc')
    (fun e => hne (e ▸ hc')) hcc hcc').1
  have h0 : ‖c - c‖ = 0 := by rw [sub_self, norm_zero]
  replace h1 := h0.symm.trans h1
  have := piSide_pos (S := P.T) P.m P.n
  linarith only [h1, this]

/-- The centres of a localisation domain which is not empty form a polymer. -/
lemma Setting.polymer_cen (P : Setting) {Z : Set (Tor (ellT P.S.L P.S.mT))} (hZ : IsLocDomain P.S (P.n + 1) Z)
    (hne : Z.Nonempty) : IsPolymerC (S := P.T) (piSide (S := P.T) P.m P.n) (P.cen Z) := by
  have hs := P.side_eq
  obtain ⟨C, hC, hZC, hconn⟩ := hZ
  rw [← hs] at hC hZC hconn
  have hmem : ∀ c, c ∈ P.cen Z ↔ c ∈ C := by
    have hfin : C.Finite := (lat_piSide_finite (S := P.T) P.hmn).subset hC
    have h := P.cen_union (C := hfin.toFinset) fun c hc => hC (hfin.mem_toFinset.1 hc)
    have e : (⋃ c ∈ hfin.toFinset, cell P.side c) = Z := by
      rw [hZC]
      ext z
      exact ⟨fun hz => by obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 hz; exact mem_iUnion₂.2 ⟨c, hfin.mem_toFinset.1 hc, h⟩,
        fun hz => by obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 hz; exact mem_iUnion₂.2 ⟨c, hfin.mem_toFinset.2 hc, h⟩⟩
    rw [e] at h
    exact fun c => by rw [h]; exact hfin.mem_toFinset
  refine ⟨?_, fun c hc c' hc' => ?_⟩
  · obtain ⟨z, hz⟩ := hne
    rw [hZC] at hz
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
    exact ⟨c, (hmem c).2 hc⟩
  · refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hconn c ((hmem c).1 hc) c' ((hmem c').1 hc'))
    exact ⟨Finset.mem_coe.2 ((hmem a).2 hab.1), Finset.mem_coe.2 ((hmem b).2 hab.2.1), hab.2.2⟩

/-- The union of the cubes of a polymer is a localisation domain which is not empty. -/
lemma Setting.locDomain_union (P : Setting) {C : Finset (Tor (ellT P.S.L P.S.mT))}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT P.S.L P.S.mT) P.side) (hp : IsPolymerC (S := P.T) (piSide (S := P.T) P.m P.n) C) :
    IsLocDomain P.S (P.n + 1) (⋃ c ∈ C, cell P.side c) ∧ (⋃ c ∈ C, cell P.side c).Nonempty := by
  constructor
  · unfold IsLocDomain
    rw [← P.side_eq]
    refine ⟨(C : Set _), fun c hc => hC c (Finset.mem_coe.1 hc), rfl, fun c hc c' hc' => ?_⟩
    exact Relation.ReflTransGen.mono (fun a b hab => hab) _ _ (hp.2 c hc c' hc')
  · obtain ⟨c, hc⟩ : ∃ c : Tor (ellT P.S.L P.S.mT), c ∈ C := hp.1
    refine ⟨c, mem_iUnion₂.2 ⟨c, hc, (mem_cell (p := ellT P.S.L P.S.mT)).2 ?_⟩⟩
    rw [sub_self, norm_zero]
    exact div_nonneg (piSide_pos (S := P.T) P.m P.n).le zero_le_two

end PairTerms

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep JacReal
  JacZ ParamExp

variable {N : ℕ} [NeZero N]

/-- **The domains of `𝐃_j` which contain a point** are the unions of the connected sets of cubes. -/
lemma locDomain_sum (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (f : Set (Tor (ellT S.L S.mT)) → ℂ) (z : Tor (ellT S.L S.mT)) :
    ∑ᶠ (Y : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S j Y ∧ z ∈ Y), f Y =
      ∑ W ∈ Finset.univ.filter fun W => (scaleGrid S j).Conn W ∧ z ∈ gset S j W, f (gset S j W) := by
  have hb : BijOn (gset S j) (↑(Finset.univ.filter fun W => (scaleGrid S j).Conn W ∧ z ∈ gset S j W) :
      Set (Finset (scaleGrid S j).Idx)) {Y | IsLocDomain S j Y ∧ z ∈ Y} := by
    refine ⟨fun W hW => ?_, fun W _ W' _ h => ?_, fun Y hY => ?_⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hW)
      exact ⟨isLocDomain_gset hj h1, h2⟩
    · have h1 := congrArg (scaleCubesIn S hj) h
      rwa [cubesIn_gset, cubesIn_gset] at h1
    · obtain ⟨h1, h2⟩ : IsLocDomain S j Y ∧ z ∈ Y := hY
      have e := gset_cubesIn hj h1.isCubeUnion
      exact ⟨scaleCubesIn S hj Y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, conn_cubesIn hj h1 ⟨z, h2⟩,
        by rw [e]; exact h2⟩), e⟩
  exact (finsum_mem_eq_of_bijOn (g := f) (gset S j) hb fun _ _ => rfl).symm.trans (finsum_mem_coe_finset _ _)

/-- **The polymers of `π_{n+1}`** as sets of centres and as connected sets of indices. -/
lemma sum_polymers (P : PairTerms.Setting) (f : Finset (Tor (ellT P.S.L P.S.mT)) → ℂ) :
    ∑ C ∈ (lat_piSide_finite (S := P.T) P.hmn).toFinset.powerset.filter
        (fun C => IsPolymerC (S := P.T) (piSide (S := P.T) P.m P.n) C), f C =
      ∑ W ∈ Finset.univ.filter fun W => (scaleGrid P.S (P.n + 1)).Conn W, f (P.cen (gset P.S (P.n + 1) W)) := by
  have hj : P.n + 1 ≤ P.S.k := P.hn
  have hlat : ∀ C ∈ (lat_piSide_finite (S := P.T) P.hmn).toFinset.powerset, ∀ c ∈ C, c ∈ Lat (ellT P.S.L P.S.mT) P.side :=
    fun C hC c hc => (Set.Finite.mem_toFinset _).1 (Finset.mem_powerset.1 hC hc)
  have hne : ∀ W : Finset (scaleGrid P.S (P.n + 1)).Idx, (scaleGrid P.S (P.n + 1)).Conn W → (gset P.S (P.n + 1) W).Nonempty :=
    fun W hW => by
      obtain ⟨c, hc⟩ := hW.nonempty
      exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell P.S (P.n + 1) c⟩⟩
  symm
  refine Finset.sum_bij' (fun W _ => P.cen (gset P.S (P.n + 1) W)) (fun C _ => scaleCubesIn P.S hj (⋃ c ∈ C, cell P.side c))
    (fun W hW => ?_) (fun C hC => ?_) (fun W hW => ?_) (fun C hC => ?_) fun _ _ => rfl
  · have h := (Finset.mem_filter.1 hW).2
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c hc => (Set.Finite.mem_toFinset _).2 (P.mem_cen.1 hc).1, ?_⟩
    exact P.polymer_cen (isLocDomain_gset hj h) (hne W h)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
    obtain ⟨h3, h4⟩ := P.locDomain_union (hlat C h1) h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, conn_cubesIn hj h3 h4⟩
  · have h := isLocDomain_gset hj (Finset.mem_filter.1 hW).2
    have e : (⋃ c ∈ P.cen (gset P.S (P.n + 1) W), cell P.side c) = gset P.S (P.n + 1) W :=
      Set.ext fun _ => P.mem_cen_union h.isCubeUnion
    show scaleCubesIn P.S hj (⋃ c ∈ P.cen (gset P.S (P.n + 1) W), cell P.side c) = W
    rw [e, cubesIn_gset]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
    show P.cen (gset P.S (P.n + 1) (scaleCubesIn P.S hj (⋃ c ∈ C, cell P.side c))) = C
    exact (congrArg P.cen (gset_cubesIn hj (P.locDomain_union (hlat C h1) h2).1.isCubeUnion)).trans (P.cen_union (hlat C h1))

/-! ### The Gaussian integral in the coordinates of the bonds -/

section Gauss

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} (R : Set (LBond T))

/-- The `𝔤`-valued functions on `R` in their coordinates. -/
def coordE : (Cix hG R → ℝ) ≃ₗ[ℝ] realOn hG R where
  toFun x := ⟨cvec hG R (cV x), cvec_realOn hG R x⟩
  map_add' x y := Subtype.ext (by
    show cvec hG R (cV (x + y)) = cvec hG R (cV x) + cvec hG R (cV y)
    rw [show cV (x + y) = cV x + cV y from funext fun i => Complex.ofReal_add _ _]
    exact map_add (cvecL hG R) _ _)
  map_smul' r x := Subtype.ext (by
    show cvec hG R (cV (r • x)) = r • cvec hG R (cV x)
    rw [show cV (r • x) = (r : ℂ) • cV x from funext fun i => Complex.ofReal_mul _ _]
    exact (map_smul (cvecL hG R) (r : ℂ) _).trans (Complex.coe_smul r _))
  invFun μ i := (cco hG R μ.1 i).re
  left_inv x := funext fun i => by
    show (cco hG R (cvec hG R (cV x)) i).re = x i
    rw [cco_cvec]
    exact Complex.ofReal_re _
  right_inv μ := Subtype.ext (by
    obtain ⟨h1, h2⟩ := (mem_realOn hG).1 μ.2
    show cvec hG R (cV fun i => (cco hG R μ.1 i).re) = μ.1
    rw [show (cV fun i => (cco hG R μ.1 i).re) = cco hG R μ.1 from funext fun i => ntr_eb_real hG i.2 (h2 i.1.1),
      cvec_cco hG fun c _ => (GaugeGroup.mem_lie_iff.1 (h2 c)).1, h1])

lemma coordE_apply (x : Cix hG R → ℝ) : (coordE hG R x : LBond T → Matrix (Fin N) (Fin N) ℂ) = cvec hG R (cV x) := rfl

/-- **The Gaussian integral** `∫e^{-½⟨A, ΓA⟩}dA` over the `𝔤`-valued functions on `R`. -/
def gaussInt (Γ : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Cix hG R), Real.exp (-(formB (cvec hG R (cV (WithLp.ofLp x))) (Γ (cvec hG R (cV (WithLp.ofLp x))))) / 2)

/-- The integral in the coordinates of a numbering of the coordinates. -/
lemma gaussInt_eq (Γ : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)) {d : ℕ}
    (e : Cix hG R ≃ Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(formB
      ((∑ i, x i • ((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : realOn hG R) : LBond T → Matrix (Fin N) (Fin N) ℂ)
      (Γ ((∑ i, x i • ((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : realOn hG R) :
        LBond T → Matrix (Fin N) (Fin N) ℂ))) / 2) = gaussInt hG R Γ := by
  have hs : ∀ x : EuclideanSpace ℝ (Fin d), (∑ i, x i • ((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : realOn hG R) =
      coordE hG R fun i => x (e i) := fun x => by
    have h1 := (Module.Basis.ofEquivFun (coordE hG R).symm).equivFun_symm_apply fun i => x (e i)
    rw [Module.Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm] at h1
    rw [h1]
    refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  have hm := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).measurePreserving
  refine (hm.integral_comp' (f := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toHomeomorph.toMeasurableEquiv) _).symm.trans ?_
  unfold gaussInt
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : (fun i => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) (e i)) = WithLp.ofLp x := funext fun i => by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    exact congrArg (WithLp.ofLp x) (e.symm_apply_apply i)
  have e2 : ((∑ i, (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) i •
      ((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : realOn hG R) : LBond T → Matrix (Fin N) (Fin N) ℂ) =
      cvec hG R (cV (WithLp.ofLp x)) := by rw [hs, coordE_apply, e1]
  exact congrArg (fun v => Real.exp (-(formB v (Γ v)) / 2)) e2

/-- The matrix of a positive operator is positive. -/
lemma mreal_posDef {Γ : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    (hB : ∀ μ ∈ realOn hG R, Γ μ ∈ realOn hG R)
    (hs : ∀ μ ∈ realOn hG R, ∀ ν ∈ realOn hG R, formB (Γ μ) ν = formB μ (Γ ν))
    (hp : ∀ μ ∈ realOn hG R, μ ≠ 0 → 0 < formB (Γ μ) μ) : (mreal hG R Γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm (mreal_symm hG hB hs)) fun x hx => ?_
  have h0 : cvec hG R (cV x) ≠ 0 := fun h => hx (by
    have h2 : coordE hG R x = coordE hG R 0 := by
      rw [map_zero]
      exact Subtype.ext h
    exact (coordE hG R).injective h2)
  have h1 := hp _ (cvec_realOn hG R x) h0
  rw [hs _ (cvec_realOn hG R x) _ (cvec_realOn hG R x), ← cvec_mreal hG hB, formB_cvec] at h1
  exact h1

/-- The Gaussian integral of a positive operator is positive. -/
lemma gaussInt_pos {Γ : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    (hB : ∀ μ ∈ realOn hG R, Γ μ ∈ realOn hG R)
    (hs : ∀ μ ∈ realOn hG R, ∀ ν ∈ realOn hG R, formB (Γ μ) ν = formB μ (Γ ν))
    (hp : ∀ μ ∈ realOn hG R, μ ≠ 0 → 0 < formB (Γ μ) μ) : 0 < gaussInt hG R Γ := by
  have hP := mreal_posDef hG R hB hs hp
  have hr := (root_re_pos hP).1
  have hi : Integrable fun x : Cix hG R → ℝ => Real.exp (-(1 / 2) * (x ⬝ᵥ (mreal hG R Γ *ᵥ x))) := by
    have h := (integrable_gdens hP).const_mul ((root (cM (mreal hG R Γ))).re)⁻¹
    refine h.congr (Eventually.of_forall fun x => ?_)
    show _⁻¹ * (_ * Real.exp _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hi' := (PiLp.volume_preserving_ofLp (Cix hG R)).integrable_comp_of_integrable hi
  unfold gaussInt
  refine integral_exp_pos (hi'.congr (Eventually.of_forall fun x => ?_))
  show Real.exp (-(1 / 2) * (WithLp.ofLp x ⬝ᵥ (mreal hG R Γ *ᵥ WithLp.ofLp x))) =
    Real.exp (-(formB (cvec hG R (cV (WithLp.ofLp x))) (Γ (cvec hG R (cV (WithLp.ofLp x))))) / 2)
  rw [← cvec_mreal hG hB, formB_cvec]
  congr 1
  ring

/-- The basis of the coordinates is orthonormal. -/
lemma coord_orth {d : ℕ} (e : Cix hG R ≃ Fin d) (i j : Fin d) :
    formB (((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : LBond T → Matrix (Fin N) (Fin N) ℂ)
      (((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) j : LBond T → Matrix (Fin N) (Fin N) ℂ) = if i = j then 1 else 0 := by
  have h : ∀ i : Fin d, (((Module.Basis.ofEquivFun (coordE hG R).symm).reindex e) i : LBond T → Matrix (Fin N) (Fin N) ℂ) =
      cvec hG R (cV (Pi.single (e.symm i) (1 : ℝ))) := fun i => by
    rw [Module.Basis.reindex_apply, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm, coordE_apply]
  rw [h, h, formB_cvec, single_one_dotProduct]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne fun h' => hij (e.symm.injective h'), ite_eq_right hij]

end Gauss

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **The logarithm of `Γ_S/γ_r` at the background** is the sum of the family of its walks. -/
theorem ActStep.log_ops {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
    {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
    (A : ActStep hG rM F hj hmw hC γ CD) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {Φ : Quad (TT) N}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (hSb : Sb ⊆ bStarO S n) :
    ∃ Lg : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ),
      IsWalkExpansion (A.KL Sb) Φ Lg ∧
      (∀ μ ∈ realOn hG (ulpS S mw hmw hC Sb), Lg μ ∈ realOn hG (ulpS S mw hmw hC Sb)) ∧
      ∀ v ∈ realOn hG (ulpS S mw hmw hC Sb), ∀ l : ℝ, 0 < l → GB hG Φ σ Sb v = (l : ℂ) • v →
        Lg v = ((Real.log (l / F.γr) : ℝ) : ℂ) • v := by
  obtain ⟨Lg, -, h1, h2, h3⟩ := (A.fam Sb hSb).2.expL Φ h.good σ h.st h.real h.symm h.pos
  exact ⟨Lg, h1, h2, h3⟩

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **The sum of the new terms over the points is the sum of the three terms over the polymers.** -/
theorem sum_newE {Br : ℝ} (hBr : 1 ≤ Br) (U : Config N (SequenceAverages.N0 𝒢.S)) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W,
        X.stepSum 𝒱 Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) := by
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hfin := 𝒢.S.finite_TL hj
  have h1 : ∀ z : 𝒢.Tr, regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W,
        if z ∈ X.gs W then X.newE 𝒱 Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) z else 0 := fun z => by
    refine (locDomain_sum 𝒢.S hj (fun Y => X.newE 𝒱 Br hBr Y (currentPair 𝒢.S hG Y U) z) z).trans ?_
    rw [← Finset.filter_filter, Finset.sum_filter]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hWc := (Finset.mem_filter.1 hW).2
  rw [← Finset.sum_filter]
  have e : ((hfin.toFinset.filter fun z => z ∈ X.gs W : Finset 𝒢.Tr) : Set 𝒢.Tr) = 𝒢.S.TL (n + 1) ∩ X.gs W := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
    exact Iff.rfl
  have hc : (hfin.toFinset.filter fun z => z ∈ X.gs W).card = (𝒢.S.TL (n + 1) ∩ X.gs W).ncard := by
    rw [← e, ncard_coe_finset]
  have hne : (𝒢.S.TL (n + 1) ∩ X.gs W).Nonempty := by
    obtain ⟨c, hc⟩ := hWc.nonempty
    exact ⟨_, refSite_mem_TL 𝒢.S (n + 1) c, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
  have h0 : (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 ((ncard_pos (hfin.inter_of_left _)).2 hne).ne')
  show ∑ _z ∈ hfin.toFinset.filter fun z => z ∈ X.gs W, (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * _ = _
  rw [Finset.sum_const, hc, nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast, mul_inv_cancel₀ h0, one_mul]

/-! ### The determinant -/

-- the families are long sums of families of walks: a comparison must not unfold them
attribute [local irreducible] ActStep.IL ActStep.ωL ActStep.KL in
/-- **`𝖤^d` at the restriction of the background** is the value of `lem:determinant-polymers` at the background quadruple. -/
theorem Ed_bg (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {Br : ℝ}
    (hBr : 1 ≤ Br) {Z : Set 𝒢.Tr} (hZΛ : Z ⊆ 𝒢.Λ) (hZc : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) (n + 1)) Z)
    (hq : 𝒢.bg Z ∈ PairTerms.space hG (X.pset Br hBr) Z) :
    PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z (𝒢.bg Z) =
      WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset ((X.pset Br hBr).cen Z)
        X.qBg := by
  obtain ⟨C⟩ := hq
  have hΩ : Z ⊆ 𝒢.S.Ω (n + 1) := hZΛ.trans X.inner.sub
  rw [PairTerms.EdPair_eq hGc hconn (X.det Br hBr).hSE (X.det Br hBr).Sset hΩ hZc C]
  have e : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) hG 𝒢.D.U⟩ :=
    pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_regular.1
  have hvok : WalkFamilies.VOk G X.qBg := ⟨fun μ x => by rw [e]; exact X.lieC (𝒢.D.U_regular.1 μ x), X.bg.good.2.2.1⟩
  have hOk : ∀ Φ Φ' : Quad (X.pset Br hBr).T N, WalkFamilies.VOk G Φ → WalkFamilies.VOk G Φ' →
      WalkFamilies.VOk G ⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩ := fun Φ Φ' h h' => ⟨h.1, h'.2⟩
  refine Ed_congr_local hG (X.pset Br hBr).hmn (X.det Br hBr).hSE (X.det Br hBr).hK.local_quad (X.det Br hBr).hloc hOk
    (X.det Br hBr).Sset ((X.pset Br hBr).cen Z) (PairTerms.walks_sub_Xminus hZc) hvok (C.r.vok hGc hconn)
    (X.bg.good.1.mono (subset_univ _)) (PairTerms.RepC.admissible (P := X.pset Br hBr) (Z := Z) hΩ hZc C) (fun i y hy hy' => ?_) fun μ x hx => ?_
  · have hb : (i, y) ∈ RetainedVariational.supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) :=
      ⟨((X.pset Br hBr).mem_cen_union hZc).1 hy, ((X.pset Br hBr).mem_cen_union hZc).1 hy'⟩
    refine (currentPair_values hG 𝒢.D.U hb).1.trans ?_
    rw [e]
  · replace hx := (X.pset Br hBr).interior_cen hZc hx
    have hb : (μ, x) ∈ RetainedVariational.supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := hx.1
    refine (C.r.q1_J μ x hx).trans ((currentPair_values hG 𝒢.D.U hb).2.trans ?_)
    rw [e]
    exact (congrFun (congrFun (quad_J (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U _) μ) x).symm

/-- **The Gaussian integral** `∫e^{-½⟨A, ΓA⟩}dA` of the step, over the `𝔤`-valued functions on `𝖻^*(Λ)`. -/
def gauss : ℝ := gaussInt hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs) (GB hG X.qBg X.σ 𝒢.bs)

/-- The number `#𝖻^*(Λ)` of the bonds. -/
def nBonds : ℕ := (Finset.univ.filter fun b : LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) => b ∈ sBondSet 𝒢.S n 𝒢.bs).card

/-- The bonds of the family of the determinant, as bonds of the walk sequence. -/
abbrev Sb (Br : ℝ) (hBr : 1 ≤ Br) : Finset (LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) := (X.det Br hBr).Sset

attribute [local irreducible] ActStep.IL ActStep.ωL ActStep.KL in
/-- **`lem:determinant-polymers`(iii) at the step**: the logarithm of the Gaussian integral is the sum of the terms `𝖤^d` of the
polymers at the background quadruple. -/
theorem sum_Ed {Br : ℝ} (hBr : 1 ≤ Br) : 0 < X.gauss ∧ ((Real.log X.gauss : ℝ) : ℂ) =
    ((((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) : ℝ) : ℂ) +
      ∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W,
        WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset
          ((X.pset Br hBr).cen (X.gs W)) X.qBg := by
  -- the set of the bonds
  obtain ⟨R, hR⟩ : ∃ R : Set (LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)), R = ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs := ⟨_, rfl⟩
  have hS : (X.Sb Br hBr : Set (LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))) = R := by
    rw [hR]
    exact Set.ext fun b => StepMap.mem_det_Sset X Br hBr b
  obtain ⟨Sq, hSq, -⟩ := bg_ops X.A X.bg X.bs_sub
  have hs := X.bg.symm
  have hp := X.bg.pos
  obtain ⟨Lg, hexp, hLV, hLe⟩ := X.A.log_ops X.bg X.bs_sub
  have hg : X.gauss = gaussInt hG R (GB hG X.qBg X.σ 𝒢.bs) := by rw [hR]; rfl
  rw [← hR] at hSq hs hp hLV hLe
  subst hS
  have hκ : 1 ≤ (X.det Br hBr).κ₁ := le_trans (by norm_num) (X.det Br hBr).hκ₁
  have he := coord_orth hG (X.Sb Br hBr : Set (LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))
    (Fintype.equivFin (Cix hG (X.Sb Br hBr : Set (LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))))
  obtain ⟨-, h⟩ := determinant_polymers_iii hG (X.pset Br hBr).hmn (X.pset Br hBr).h4L (X.pset Br hBr).hMwm (X.pset Br hBr).hΩT
    (X.det Br hBr).hsep (X.pset Br hBr).hRM (X.det Br hBr).hK (X.det Br hBr).hδ (fun ι Φ => (X.det Br hBr).hKl ι Φ) hκ
    (X.det Br hBr).hδM (X.det Br hBr).Sset (Φ := X.qBg) X.bg.good.1 (GB hG X.qBg X.σ 𝒢.bs) hSq hs hp X.walks.2.2.2.2 Lg hexp hLV hLe
    ((Module.Basis.ofEquivFun (coordE hG _).symm).reindex (Fintype.equivFin _)) (fun i => (he i i).trans (ite_eq_left rfl))
    (fun i j hij => (he i j).trans (ite_eq_right hij))
  have hf : ∀ {α : Type} [Fintype α] (p : α → Prop) (I : DecidablePred p) (a : α), p a ↔ a ∈ @Finset.filter α p I Finset.univ :=
    fun p I a => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
  have hn : (X.det Br hBr).Sset.card = X.nBonds := by
    unfold nBonds
    exact congrArg Finset.card (Finset.ext fun b => (StepMap.mem_det_Sset X Br hBr b).trans (hf _ _ b))
  rw [gaussInt_eq, hn, sum_polymers (X.pset Br hBr) fun C =>
    WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset C X.qBg] at h
  exact ⟨by rw [hg]; exact gaussInt_pos hG _ hSq hs hp,
    (congrArg (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) hg).trans h⟩

/-! ### The Jacobian -/

/-- The average `Mⁿ(U_{n+1})` of the background. -/
def avg (_ : FluctStep 𝔫 𝒢 𝒞) : Config N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) :=
  RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k 𝒢.D.U n

/-- The first end of the positive bond `c` of `T^{(n+1)}` as a site of `T^{(n)}`. -/
abbrev bot (_ : FluctStep 𝔫 𝒢 𝒞) (c : Bd 𝒢.S (n + 1)) : Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) :=
  RetainedUnit.cm (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n c

/-- **The number `𝗓_c` of the restriction of the background** to a set which contains the box of `c` is that of the
background. -/
theorem zc_bg {Br : ℝ} (hBr : 1 ≤ Br) {Z : Set 𝒢.Tr} (hZΛ : Z ⊆ 𝒢.Λ) {c : Bd 𝒢.S (n + 1)}
    (hc : PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2) = Z) :
    PairTerms.zc hG (X.pset Br hBr) c (pairConfig 𝒢.S (𝒢.bg Z)) = JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) := by
  obtain ⟨-, hcO, hball⟩ := PairTerms.bond_hyps (P := X.pset Br hBr) (hZΛ.trans X.inner.sub) hc
  obtain ⟨q₀, -, hqn, hx, hsub⟩ := PairTerms.cube_at_bond (P := X.pset Br hBr) ((by norm_num : 3 ≤ 27).trans 𝒢.step.sep) c hcO hball
  have hbox := PairTerms.box_sub_enl9 (P := X.pset Br hBr) c hcO hqn hx
  have hZ : ∀ z ∈ DeltaP (X.bot c) (hS 𝒢.S), blockN 𝒢.S n z ⊆ RetainedSmallField.fineSet 𝒢.S Z := fun z hz x hxz =>
    (hsub (hbox (Set.mem_biUnion hz hxz))).1
  have hlev := (X.pset Br hBr).hlev
  refine PairTerms.zJ_congr hG (by have := hlev n; exact le_trans (by omega) this) fun ν z hνz => ?_
  exact Vq_local_blocks 𝒢.S 𝒢.step.lt_k.le hlev (Q := RetainedSmallField.fineSet 𝒢.S Z)
    (fun κ x hx hx' => (currentPair_values hG 𝒢.D.U ⟨hx, hx'⟩).1) (hZ z (inBc_deltaP hνz.1)) (hZ _ (inBc_deltaP hνz.2))

/-- **Every positive bond of `T^{(n+1)}` has exactly one polymer `X_c`**: the sum of the terms `𝖹` over the polymers is the sum
of the numbers `𝗓_c` over the bonds. -/
theorem sum_Zd {Br : ℝ} (hBr : 1 ≤ Br) (hΛ : 𝒢.Λ = Set.univ) :
    ∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W, X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) =
      ∑ c : Bd 𝒢.S (n + 1), JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) := by
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hL4 : 4 ≤ 𝒢.S.L := (by norm_num : 4 ≤ 49).trans X.L49
  have hX := fun c : Bd 𝒢.S (n + 1) => PairTerms.Xc_isLocDomain hL4 hj (levelPoint 𝒢.S (n + 1) c.2)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (g := fun c : Bd 𝒢.S (n + 1) => scaleCubesIn 𝒢.S hj (PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2)))
    (fun c _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, conn_cubesIn hj (hX c).1 (hX c).2⟩)]
  refine Finset.sum_congr rfl fun W _ => ?_
  have hiff : ∀ c : Bd 𝒢.S (n + 1), PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2) = X.gs W ↔
      scaleCubesIn 𝒢.S hj (PairTerms.Xc 𝒢.S n (levelPoint 𝒢.S (n + 1) c.2)) = W := fun c =>
    ⟨fun h => by rw [h]; exact cubesIn_gset hj W, fun h => by
      have h1 := gset_cubesIn hj (hX c).1.isCubeUnion
      rw [h] at h1
      exact h1.symm⟩
  refine (Finset.sum_congr (Finset.filter_congr fun c _ => hiff c) fun c hc => ?_ : PairTerms.ZPair hG (X.pset Br hBr) (X.gs W) _ = _)
  exact X.zc_bg hBr (hΛ ▸ subset_univ _) ((hiff c).2 (Finset.mem_filter.1 hc).2)

/-- **`lem:jacobian-factor`(iv) at the background**: the maps `Lq_c` at the average of the background map `𝔤` to itself, their
determinants are positive, and `e^{𝗓_c} = σ₀L^{-3d}(σ₀|det(Lq_c)|)⁻¹`. -/
theorem exp_zc (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hΛ : 𝒢.Λ = Set.univ) :
    ∃ hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie, ∀ c,
      0 < LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c))) ∧ ∀ σ₀ : ℝ, 0 < σ₀ →
        Complex.exp (JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)) =
          ((σ₀ * ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹ *
            (σ₀ * |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c)))|)⁻¹ : ℝ) : ℂ) := by
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨hreal, hrM, r, hr, hrMG⟩ := X.real
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW h => by
    obtain ⟨A, hA, -, -, h1, -⟩ := hr.chart W hW h
    rw [h1, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    exact hA
  obtain ⟨hV, hcs, -⟩ := X.bg.st
  have hcO : ∀ c : Bd 𝒢.S (n + 1), c ∈ X.σ.cset := fun c =>
    (hcs c).2 (Or.inl (X.inner.sub (hΛ ▸ Set.mem_univ _)))
  have hU : X.qBg.U = 𝒢.D.U := congrArg Quad.U (pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_regular.1)
  have hV' : X.σ.Vref = X.avg := hV.trans (congrArg (fun V => RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU)
  have hh : 1 ≤ hS 𝒢.S := by have := SequenceAverages.L_eq 𝒢.S; have := X.L49; omega
  have hm : 1 ≤ 𝒢.S.mT := le_trans (by norm_num) (X.pset 1 le_rfl).two_le_mT
  have hB := fun c => coordBondHyp X.σ hh hm hj (hcO c)
  rw [hV'] at hB
  have hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie := fun c B hB' =>
    qc_mem_lie (hB c) hG hGc hLog hrM hrMG (fun _ _ hb => coord_A_mem_lie X.σ hreal hLog hrM hrMG (hcO c) hb) hB'
  refine ⟨hq, fun c => ?_⟩
  obtain ⟨h1, h2, h3⟩ := JacF.zJ_real hG hconn (fun Y hY => qc_mem_lieC (hB c) hG hGc hr.pos hLog hrM hY) (hq c)
    ((hB c).u_G _ (Or.inl (zc_Bm (hB c).hn (X.bot c) c.1)))
    ((JacF.norm_Emap_bond hG (hB c) hGc hr.pos hLog hrM).trans (by norm_num))
  refine ⟨h2, fun σ₀ hσ => ?_⟩
  have h4 := h3 σ₀ hσ
  have hL : (2 * (hS 𝒢.S : ℝ) + 1) = (𝒢.S.L : ℝ) := by rw [SequenceAverages.L_eq 𝒢.S]; push_cast; ring
  have hL0 : (0 : ℝ) < 𝒢.S.L := Nat.cast_pos.2 𝒢.S.Lpos
  have hD : 0 < σ₀ * |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c)))| :=
    mul_pos hσ (abs_pos.2 h2.ne')
  rw [hL] at h4
  generalize σ₀ * |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c)))| = D at h4 hD ⊢
  have e : JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) = ((JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)).re : ℂ) :=
    Complex.ext rfl (by rw [h1, Complex.ofReal_im])
  have h5 : (JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)).re =
      Real.log (σ₀ * ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹ * D⁻¹) := by
    rw [Real.log_mul (mul_pos hσ (inv_pos.2 (pow_pos hL0 _))).ne' (inv_pos.2 hD).ne',
      Real.log_mul hσ.ne' (inv_pos.2 (pow_pos hL0 _)).ne', Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    linarith only [h4]
  rw [e, ← Complex.ofReal_exp, h5, Real.exp_log (mul_pos (mul_pos hσ (inv_pos.2 (pow_pos hL0 _))) (inv_pos.2 hD))]

end FluctStep

/-- **`thm:small-field-step`(iii), the identity on the torus** (`eq:step-torus-identity`): if the region of the step is the torus,
then for the family `𝐄^{(n+1)}` of the step
`exp Σ_z𝐄^{(n+1)}(U_{n+1}, z) = c_N∏_c(σ₀|det(Lq_c)|)⁻¹ ∫e^{-½⟨A, ΓA⟩}dA ∫χ^{(n)}(A)exp(Σ_Y𝐕(Y; A))dμ(A)`, the product over the
positive bonds of `T^{(n+1)}`, with `c_N = (γ_r/2π)^{N/2}(σ₀L^{-3d})^{N_c}`, `N = d #𝖻^*(𝕋)`, and `N_c` the number of the bonds `c`. -/
theorem torus_identity {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = Set.univ → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      ∃ hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie, ∀ σ₀ : ℝ, 0 < σ₀ →
        Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) 𝒢.D.U z) =
          (((𝔫.F.γr / (2 * Real.pi)) ^ (((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2) *
              (σ₀ * ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹) ^ Fintype.card (Bd 𝒢.S (n + 1)) : ℝ) : ℂ) *
            ((∏ c : Bd 𝒢.S (n + 1),
              (σ₀ * |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c)))|)⁻¹ : ℝ) : ℂ) *
            (X.gauss : ℂ) * X.integral 𝒱 := by
  obtain ⟨c₀, hc₀, r, hr, H₂⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨γ₀, hγ₀, H₁⟩ := fluctuation_space hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₀, hc₀, min γ₀ (Real.log (1 + r) / 3), lt_min hγ₀ (div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hϱ hM hΛ Br hBr hQ a₀ a₁ hR hmm
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨hq, hZ⟩ := X.exp_zc hGc hconn hΛ
  refine ⟨hq, fun σ₀ hσ => ?_⟩
  -- the terms at the restrictions of the background
  have hterm : ∀ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W,
      X.stepSum 𝒱 Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) 𝒢.D.U) = X.E 𝒱 W +
        WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset
          ((X.pset Br hBr).cen (X.gs W)) X.qBg + X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) := fun W hW => by
    have hWc := (Finset.mem_filter.1 hW).2
    have hd : IsLocDomain 𝒢.S (n + 1) (X.gs W) := isLocDomain_gset hj hWc
    have hsub : X.gs W ⊆ 𝒢.Λ := hΛ ▸ subset_univ _
    have hWF : W ⊆ X.ΛF := (gset_subset_iff hj).1 (by rw [X.gset_ΛF]; exact hsub)
    have hne : (X.gs W).Nonempty := by
      obtain ⟨c, hc⟩ := hWc.nonempty
      exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
    have hrep := (𝒱.clauses 𝒢).2.2.2.2.2 (n + 1) (by omega) le_rfl (X.gs W) hd (hsub.trans X.inner.sub) Br hBr a₀ a₁ hmm hR.pos₁
    have hmem : 𝒢.bg (X.gs W) ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ := ⟨_, _, hrep⟩
    obtain ⟨-, -, d₁, -⟩ := H₂ X hc (hγ.trans (min_le_right _ _)) hBr hR _ hsub hd hne
    obtain ⟨-, -, -, hE, -⟩ := H₁ X 𝒱 (hγ.trans (min_le_left _ _)) hϱ hM hWF hBr hQ hR _ rfl _ _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
    have h1 : X.Et 𝒱 (X.gs W) (𝒢.bg (X.gs W)) = X.E 𝒱 W := by rw [X.Et_gs 𝒱 hWF]; exact hE ⟨_, hrep⟩
    have h2 : X.Ed Br hBr (X.gs W) (𝒢.bg (X.gs W)) = WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K
        (X.det Br hBr).Sset ((X.pset Br hBr).cen (X.gs W)) X.qBg :=
      (d₁ _ hmem).trans (X.Ed_bg hGc hconn hBr hsub hd.isCubeUnion
        (X.space_sub hBr hR hr (hγ.trans (min_le_right _ _)) _ hmem))
    show X.Et 𝒱 (X.gs W) (𝒢.bg (X.gs W)) + X.Ed Br hBr (X.gs W) (𝒢.bg (X.gs W)) + X.Zd Br hBr (X.gs W) (𝒢.bg (X.gs W)) = _
    rw [h1, h2]
  obtain ⟨-, ⟨L, -, -, -, hL1, hL2⟩, -⟩ := X.background_log 𝒱
  obtain ⟨hg0, hdet⟩ := X.sum_Ed hBr
  rw [X.sum_newE 𝒱 hBr, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, Complex.exp_add,
    Complex.exp_add, ← hL2, hL1, X.sum_Zd hBr hΛ, (Complex.exp_sum _ _).trans (Finset.prod_congr rfl fun c _ => (hZ c).2 σ₀ hσ)]
  -- the determinant
  have hγr : 0 < 𝔫.F.γr := X.walks.2.2.2.2
  have h2π : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hD : Complex.exp (∑ W ∈ Finset.univ.filter fun W => (scaleGrid 𝒢.S (n + 1)).Conn W,
      WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset
        ((X.pset Br hBr).cen (X.gs W)) X.qBg) =
      (((𝔫.F.γr / (2 * Real.pi)) ^ (((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2) * X.gauss : ℝ) : ℂ) := by
    refine (congrArg Complex.exp (eq_sub_iff_add_eq'.2 hdet.symm)).trans ?_
    rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, sub_eq_neg_add, Real.exp_add,
      Real.exp_log hg0, Real.rpow_def_of_pos (div_pos hγr h2π), ← inv_div (2 * Real.pi), Real.log_inv]
    congr 3
    ring
  rw [hD, ← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  ring

end WalkFamilies

end CoreLean
