module

public import CoreLean.WilsonLoop.Core.OuterFieldLink
public import CoreLean.WilsonLoop.Core.StepBoundaryVanishing
public import CoreLean.WilsonLoop.Core.CentralPolymerLink
public import CoreLean.WilsonLoop.Core.ReadZ
public import CoreLean.WilsonLoop.Core.ReadDet
public import CoreLean.WilsonLoop.Core.ReadJacobian

@[expose] public section

/-!
# The Jacobian terms and the determinant terms at the background

Core, the proof of `thm:step-density`: the terms `𝖹(X)`, `𝖩(X)`, and `𝖤^d(X)` of the numbers `P(X)` of a step are the values of the parts of the new boundary term at
the arguments `((U, J(U)), 1, 𝐇^{(n)}(U))` of the background `U = U_{n+1}`.

* `BoundaryChangeStep.jacobianFactorPolymer_eq_sum`: `𝖹(X)` is the sum of the functions `𝗓_c` at the background.
* `BoundaryChangeStep.exists_jacobianPolymer_eq`: `𝖩(X)` is the value `jacobianVal` at these arguments.
* `detSysE_eq_detPolymer`: the value of the part `𝖤^d(X)` at a representative with the quadruple of the background.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

universe v

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Det

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

omit [CompactSpace G.carrier] in
/-- **The value of the part `𝖤^d(W)`** at a representative with the quadruple of the background is the term of the step. -/
theorem detSysE_eq_detPolymer {j : ℕ} {P : Type*} {Br : ℝ} (hBr : 1 ≤ Br) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Wf : Set (Site (SequenceAverages.N0 (X.pset Br hBr).T))}
    {f : ScaleForms N (SequenceAverages.N0 (X.pset Br hBr).T)} {p : P} {x₀ : RepArgs N (SequenceAverages.N0 (X.pset Br hBr).T) j}
    {O : Set (RepCoords hG (SequenceAverages.N0 (X.pset Br hBr).T) j)} (h : detSys hG Wf f p x₀ O) {z : RepCoords hG (SequenceAverages.N0 (X.pset Br hBr).T) j}
    (hq : (x₀.ofCoords z).quad = X.qBg) : detSysE hG (X.det Br hBr) ((X.pset Br hBr).cen (X.gs W)) f p x₀ O h z = X.detPolymer hBr W := by
  unfold detSysE FluctStep.detPolymer
  rw [hq]

end Det

namespace HistoryTests.BoundaryChangeStep

variable {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The term `𝖹(X)` of a step** is the sum of the functions `𝗓_c` of the background over the bonds `c` of `𝖼(Ω_{n+1})` with `X_c = X`. -/
theorem jacobianFactorPolymer_eq_sum {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
    {ΩDs : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW ΩDs)
    (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n)
    (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hin : IsInner S.seqDom n (gset S.seqDom (n + 1) Λ'))
    {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) α₀ α₁ E₀}
    (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion (gset S.seqDom (n + 1) Λ') hin) 𝒞)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hrr : 𝔫.rM = avgHoloRadius H.cubeTest.r C.L)
    {τ : CoordSetting G (r0 (hS S.seqDom) (avgHoloRadius H.cubeTest.r S.seqDom.L)) (hS S.seqDom) S.seqDom.mT S.seqDom.k n} (hτ : τ.Vref = X.avg)
    (hcs : ∀ c, c ∈ τ.cset ↔ c ∈ cO S.seqDom n)
    (hlink : IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
      (ℓ.stepCoordinateSets S.hLR σ.region) S.stepReference.toConfig) (X' : Finset (C.pi (n + 1) hk).Idx) :
    (S.jacobianFactorPolymer X' : ℂ) =
      ∑ c ∈ Finset.univ.filter (fun c : Bd S.seqDom (n + 1) => c ∈ cO S.seqDom n ∧ PairTerms.Xc S.seqDom n (levelPoint S.seqDom (n + 1) c.2) = gset S.seqDom (n + 1) X'),
        jacAt S.P.hG S.seqDom n (X.bot c) c.1 (hst.toStepGeometry hL Q hQ OD hNt).D.U :=
  X.centralPolymer_eq_sum hconn H.cubeTest.hr hrr (W := X') ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk)
    (g := C.levelGrid n hk) rfl rfl (W' := X')
    (fun c c' h => iff_of_eq (congrArg (fun q : (C.pi (n + 1) hk).Idx => q ∈ X') (show (c : (C.pi (n + 1) hk).Idx) = c' from funext fun ν => ZMod.val_injective _ (h ν))))
    (T := ℓ.stepCoordinateSets S.hLR σ.region) (V := S.stepReference.toConfig) (fun c => (hcs c).symm.trans (hlink.mem_cset c))
    fun c h t w hw hw' => (congrFun (congrFun (congrArg (fun V => V.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk)) hτ) t) w).symm.trans (hlink.Vref c h t w hw hw')

/-- The record of a bond of `𝖻^*(Ω_{n+1})` on the fine lattice of the sequence of the step. -/
def unitRec (S : H.BoundaryChangeStep eM₁ R₂ σ) (u : S.unitBonds) : Fin 4 × Site (SequenceAverages.N0 S.seqDom) :=
  ((C.bondOfUnitBond n hk S.unitBonds u).1, ((C.cells n hk.le).centre (C.bondOfUnitBond n hk S.unitBonds u).2).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)

/-- The bonds of `𝖲` whose end in `Ω_{n+1}` lies in the cube `X`. -/
def jacobianBonds (S : H.BoundaryChangeStep eM₁ R₂ σ) (X : Finset (C.pi (n + 1) hk).Idx) : Finset S.unitBonds :=
  Finset.univ.filter fun u => C.bondOfUnitBond n hk S.unitBonds u ∈ S.boundaryBonds ∧
    {(C.pi (n + 1) hk).cubeOf (bondSite (σ := σ) (C.bondOfUnitBond n hk S.unitBonds u))} = X

/-- **The term `𝖩(X)` of a step** is the value of the part of the Jacobian at the background. -/
theorem exists_jacobianPolymer_eq : ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx} {F hf : ScaleForms N C.size}
    {j : ℕ} {i : Fin j} {A' : σ.outerBonds Λ → LieSpace S.P.hG} {P : Type v} {Y : Finset (Site (SequenceAverages.N0 S.seqDom))},
    Λ ⊆ C.cascadeStart hk σ.region σ.R → F (i + 1) = CoreTerm.fluctForm hk (σ.outerBonds Λ) A' →
    hf (i + 1) = (ℓ.step σ S.hLR).stepBoundaryField S.P n hk S.background →
    (∀ b ∈ S.boundaryBonds, (ℓ.step σ S.hLR).toDomainSeq.covariantBoundaryField S.P.toBoundaryNumbers
      ((ℓ.step σ S.hLR).boundaryRegion n) n hk S.background b ∈ G.lie) →
    0 < S.g → (∀ u, S.g * ‖val (A' u)‖ < 1 / 64) → 0 < (H.ϑ n).toReal → (H.ϑ n).toReal ≤ 1 / 64 → (∀ b, c * ‖val (S.boundaryField b)‖ ≤ (H.ϑ n).toReal) →
    ∀ (X : Finset (C.pi (n + 1) hk).Idx) (p : P) (q : PairOn N Y),
      (S.jacobianPolymer Λ A' X : ℂ) = jacobianVal S.P.hG (S.jacobianBonds X) S.unitRec id S.g (H.ϑ n).toReal
        (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) i (fun l => Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (F l)) p
        ((q, 1, fun l => Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (hf (l + 1))) : BdArgs N _ j Y) := by
  obtain ⟨c, hc, K⟩ := exists_complexJacobianTerm_val.{0}
  refine ⟨c, hc, ?_⟩
  intro N _ G _ C H n hk eM₁ R₂ ℓ σ S Λ F hf j i A' P Y hΛ hF hhf hmem hg hA hϑ hϑ' hB X p q
  unfold jacobianPolymer CubeGrid.cubePolymer jacobianVal
  rw [Complex.ofReal_sum]
  -- the bonds off `𝖲` do not contribute
  have h0 : ∑ u ∈ Finset.univ.filter (fun u : S.unitBonds => {(C.pi (n + 1) hk).cubeOf (bondSite (σ := σ) (C.bondOfUnitBond n hk S.unitBonds u))} = X),
      (S.jacobianAt Λ A' u : ℂ) = ∑ u ∈ S.jacobianBonds X, (S.jacobianAt Λ A' u : ℂ) := by
    refine (Finset.sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩) fun u hu hu' => ?_).symm
    have h1 : C.bondOfUnitBond n hk S.unitBonds u ∉ S.boundaryBonds := fun h => hu' (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hu).2⟩)
    exact Complex.ofReal_eq_zero.2 (boundaryJacobianTerm_of_notMem h1)
  refine h0.trans (Finset.sum_congr rfl fun u hu => ?_)
  obtain ⟨-, hu1, -⟩ := mem_filter.1 hu
  obtain ⟨b, hb⟩ : ∃ b, b = C.bondOfUnitBond n hk S.unitBonds u := ⟨_, rfl⟩
  have hub : C.unitBond n hk b = u.1 := by rw [hb]; exact Equiv.apply_symm_apply _ _
  have huo : u.1 ∈ σ.outerBonds Λ := hub ▸ Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ S.hLR hΛ (hb ▸ hu1)
  have h2 : S.outerVariable Λ A' u = A' ⟨u.1, huo⟩ := extendFluct_apply_of_mem _ _ huo
  have hrec : S.unitRec u = (b.1, ((C.cells n hk.le).centre b.2).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) := by rw [hb]; rfl
  -- the values of the arguments
  have h3 : Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (F (i + 1)) (S.unitRec u).1 (S.unitRec u).2 = val (A' ⟨u.1, huo⟩) := by
    rw [hrec]
    refine (Form1.cast_apply_cast _ (F (i + 1)) b.1 _).trans ?_
    have h4 : C.unitBond n hk b ∈ σ.outerBonds Λ := hub ▸ huo
    rw [hF, CoreTerm.fluctForm_centre, Scales.fluctOnBonds_of_mem _ h4]
    exact congrArg (fun u => val (A' u)) (Subtype.ext hub)
  have h5 : unrotated i ((q, 1, fun l => Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (hf (l + 1))) : BdArgs N _ j Y) (S.unitRec u) = val (S.boundaryField b) := by
    show Ad ((1 : Site _ → (Matrix (Fin N) (Fin N) ℂ)ˣ) (S.unitRec u).2)⁻¹ (Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (hf (i + 1)) (S.unitRec u).1 (S.unitRec u).2) = _
    rw [Pi.one_apply, inv_one, Ad_one, hrec]
    refine (Form1.cast_apply_cast _ (hf (i + 1)) b.1 _).trans ?_
    rw [hhf]
    exact stepBoundaryField_eq_val hmem b
  have h6 := K (Sb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds) (Tb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region))
    (b := u) (H := fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) (X := A' ⟨u.1, huo⟩) hg hϑ hϑ' (hB _) (hA _) hu1
  refine Eq.trans ?_ (congrArg₂ (fun A B => complexJacobianTerm S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) u
    (lieOf S.P.hG A) B) h3 h5).symm
  rw [lieOf_val, hb]
  refine Eq.trans ?_ h6.symm
  unfold jacobianAt
  rw [h2]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
