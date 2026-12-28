module

public import CoreLean.StepArgs
public import CoreLean.WilsonLoop.Core.CreatedPairs

@[expose] public section

/-!
# The new term `𝐑^{(n+1)}(Z, ·)` as a function of the pair

Core (`BALABAN_CORE.tex`), `prop:step-r-family` and `thm:step-density`(iii): the domain of a new term consists of the pairs over which every pair that the step
forms, throughout the family, lies in the domain of the old term which is read at it. So a pair of the domain has a chart: the pairs with one gauge field `U` and
coordinates `(A', 𝐉)` near those of the pair are the pairs of a family of representatives at which the hypotheses of the step hold. The term reads the second
entry at the interior bonds only, and the charts are formed with the pairs whose second entry vanishes at the other bonds.

* `innerPair`: the pair with the second entry `0` at the bonds which are not interior.
* `FluctStep.CreatedChart`, `FluctStep.createdDom`, `FluctStep.createdR`: the chart, the domain, and the new term.
* `createdR_eq`: the value at a representative; `createdR_congr`: the second entry at the interior bonds; `createdR_gauge`: real pairs; `createdR_le`: the
  bound; `createdR_differentiableOn`: the holomorphy along the families of the domain.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage

variable {N : ℕ}

section Inner

variable {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))}

/-- The bond is an interior bond of the set. -/
def InnerBond (b : XBonds S W) : Prop := IsInteriorBond S (RetainedSmallField.fineSet S W) b.1.1 b.1.2

/-- **The pair with the second entry `0` at the bonds which are not interior.** -/
def innerPair (q : PairOn (N := N) S W) : PairOn (N := N) S W := (q.1, fun b => if InnerBond b then q.2 b else 0)

theorem innerPair_congr {q q' : PairOn (N := N) S W} (h1 : q.1 = q'.1) (h2 : ∀ b, InnerBond b → q.2 b = q'.2 b) : innerPair q = innerPair q' :=
  Prod.ext h1 (funext fun b => by
    show ite _ _ _ = ite _ _ _
    split_ifs with h
    · exact h2 b h
    · rfl)

theorem innerPair_innerPair (q : PairOn (N := N) S W) : innerPair (innerPair q) = innerPair q :=
  innerPair_congr rfl fun _ h => ite_eq_left h

theorem innerPair_gauge [NeZero N] (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (q : PairOn (N := N) S W) :
    innerPair (gaugePair S u q) = gaugePair S u (innerPair q) := by
  refine Prod.ext rfl (funext fun b => ?_)
  show (if InnerBond b then Ad (u b.1.2) (formValue S W q.2 b.1.1 b.1.2) else 0) = Ad (u b.1.2) (formValue S W (innerPair q).2 b.1.1 b.1.2)
  rw [formValue_on S (innerPair q).2 b.2, formValue_on S q.2 b.2]
  show _ = Ad (u b.1.2) (if InnerBond b then q.2 b else 0)
  split_ifs
  · rfl
  · exact (map_zero (AdL (u b.1.2))).symm

variable {G : GaugeGroup N}

/-- The coordinates with the second entry `0` at the bonds which are not interior. -/
def innerC (hG : G.LieInput) (S : SeqDom) (W : Set (Tor (ellT S.L S.mT))) : PairTerms.PCX hG S W →L[ℂ] PairTerms.PCX hG S W :=
  (ContinuousLinearMap.fst ℂ _ _).prod (ContinuousLinearMap.pi fun b : XBonds S W =>
    if InnerBond b then (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S W => G.lieCSubmodule hG) b).comp (ContinuousLinearMap.snd ℂ _ _) else 0)

theorem innerC_snd (hG : G.LieInput) (z : PairTerms.PCX hG S W) (b : XBonds S W) : (innerC hG S W z).2 b = if InnerBond b then z.2 b else 0 := by
  show (if InnerBond b then _ else (0 : PairTerms.PCX hG S W →L[ℂ] G.lieCSubmodule hG)) z = _
  split_ifs <;> rfl

theorem innerC_innerC (hG : G.LieInput) (z : PairTerms.PCX hG S W) : innerC hG S W (innerC hG S W z) = innerC hG S W z :=
  Prod.ext rfl (funext fun b => by
    rw [innerC_snd, innerC_snd]
    split_ifs <;> rfl)

theorem innerPair_mkPair [NeZero N] (hG : G.LieInput) (U : SupportedConfig S (RetainedSmallField.fineSet S W) N) (z : PairTerms.PCX hG S W) :
    innerPair (PairTerms.mkPair hG S U z) = PairTerms.mkPair hG S U (innerC hG S W z) :=
  Prod.ext rfl (funext fun b => by
    show (if InnerBond b then ((z.2 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) else 0) = (((innerC hG S W z).2 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)
    rw [innerC_snd]
    split_ifs <;> rfl)

theorem innerPair_mem_manifold (hG : G.LieInput) {q : PairOn (N := N) S W} (h : q ∈ PairManifold S G W) : innerPair q ∈ PairManifold S G W := fun b =>
  ⟨(h b).1, by
    show (if InnerBond b then q.2 b else 0) ∈ G.lieC
    split_ifs
    · exact (h b).2
    · exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)⟩

theorem differentiableOn_innerPair {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → PairOn (N := N) S W} {O : Set V}
    (h : DifferentiableOn ℂ (fun v => pairCoords S (φ v)) O) : DifferentiableOn ℂ (fun v => pairCoords S (innerPair (φ v))) O := by
  refine h.fst.prodMk (differentiableOn_pi.2 fun b => ?_)
  show DifferentiableOn ℂ (fun v => if InnerBond b then (φ v).2 b else 0) O
  split_ifs
  · exact differentiableOn_pi.1 h.snd b
  · exact differentiableOn_const 0

end Inner

variable [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (I : X.CreatedInput O)

/-- **A chart of representatives at a pair**: a family of representatives over all the coordinates near those of the pair, with one gauge field. -/
structure CreatedChart (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (q : PairOn (N := N) 𝒢.S (X.gs Z)) where
  m : ℕ
  E : (Fin m → ℂ) ≃L[ℂ] PairTerms.PCX hG 𝒢.S (X.gs Z)
  D : Set (Fin m → ℂ)
  f : CreatedFam I Z m D
  z₀ : Fin m → ℂ
  mem : z₀ ∈ D
  fam : ∀ z ∈ D, f.q z = PairTerms.mkPair hG 𝒢.S f.U (innerC hG 𝒢.S (X.gs Z) (E z))
  at_eq : f.q z₀ = innerPair q
  small : ∀ b, ‖PairConcrete.aC 𝒢.S • (((E z₀).1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024
  a₀_le : f.a₀ ≤ I.b₀
  a₁_le : f.a₁ ≤ I.b₁

/-- **The domain of the new term** (`thm:step-density`(iii)). -/
def createdDom (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Set (PairOn (N := N) 𝒢.S (X.gs Z)) := {q | Nonempty (CreatedChart I Z q)}

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)

/-- **The new term `𝐑^{(n+1)}(Z, ·)`** as a function of the pair, zero off its domain. -/
def createdR (q : PairOn (N := N) 𝒢.S (X.gs Z)) : ℂ := if h : Nonempty (CreatedChart I Z q) then h.some.f.val 𝒱 hZ hZc h.some.z₀ else 0

variable {I}

/-- The value at a representative. -/
theorem createdR_eq {q : PairOn (N := N) 𝒢.S (X.gs Z)} (hq : q ∈ createdDom I Z) {m : ℕ} {D : Set (Fin m → ℂ)} (g : CreatedFam I Z m D) {z : Fin m → ℂ}
    (hz : z ∈ D) (e : g.q z = innerPair q) : createdR 𝒱 I hZ hZc q = g.val 𝒱 hZ hZc z := by
  have hq' : Nonempty (CreatedChart I Z q) := hq
  rw [createdR, dite_eq_left hq']
  refine g.val_pair 𝒱 hZ hZc hq'.some.f hz hq'.some.mem (u := fun _ => 1) (fun _ => G.carrier.one_mem) (.inl fun _ => rfl) ?_
  rw [hq'.some.at_eq, e, gaugePair_one]

/-- A chart of a pair is a chart of every pair with the same configuration and the same second entry at the interior bonds. -/
theorem mem_createdDom_congr {q q' : PairOn (N := N) 𝒢.S (X.gs Z)} (h : innerPair q = innerPair q') : q ∈ createdDom I Z ↔ q' ∈ createdDom I Z :=
  ⟨fun ⟨c⟩ => ⟨{ c with at_eq := c.at_eq.trans h }⟩, fun ⟨c⟩ => ⟨{ c with at_eq := c.at_eq.trans h.symm }⟩⟩

theorem createdR_congr {q q' : PairOn (N := N) 𝒢.S (X.gs Z)} (h : innerPair q = innerPair q') : createdR 𝒱 I hZ hZc q = createdR 𝒱 I hZ hZc q' := by
  by_cases hq : q ∈ createdDom I Z
  · have hq' := (mem_createdDom_congr h).1 hq
    obtain ⟨c⟩ := id hq
    rw [createdR_eq 𝒱 hZ hZc hq c.f c.mem c.at_eq, createdR_eq 𝒱 hZ hZc hq' c.f c.mem (c.at_eq.trans h)]
  · have hq' : q' ∉ createdDom I Z := fun h' => hq ((mem_createdDom_congr h).2 h')
    have h1 : ¬ Nonempty (CreatedChart I Z q) := hq
    have h2 : ¬ Nonempty (CreatedChart I Z q') := hq'
    rw [createdR, createdR, dite_eq_right h1, dite_eq_right h2]

/-- **The invariance at real pairs** (`cor:step-r-invariance`(i)); the second entry has to be real at the interior bonds. -/
theorem createdR_gauge {q : PairOn (N := N) 𝒢.S (X.gs Z)} (hq : q ∈ createdDom I Z) (hr : 𝒢.PairReal (innerPair q))
    {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) (hqu : gaugePair 𝒢.S u q ∈ createdDom I Z) :
    createdR 𝒱 I hZ hZc (gaugePair 𝒢.S u q) = createdR 𝒱 I hZ hZc q := by
  obtain ⟨c⟩ := id hq
  obtain ⟨c'⟩ := id hqu
  rw [createdR_eq 𝒱 hZ hZc hq c.f c.mem c.at_eq, createdR_eq 𝒱 hZ hZc hqu c'.f c'.mem c'.at_eq]
  exact c.f.val_pair 𝒱 hZ hZc c'.f c.mem c'.mem hu (.inr (c.at_eq ▸ hr)) (by rw [c'.at_eq, c.at_eq, innerPair_gauge])

/-- **The bound `eq:step-r-bound`.** -/
theorem createdR_le (q : PairOn (N := N) 𝒢.S (X.gs Z)) (hq : q ∈ createdDom I Z) : ‖createdR 𝒱 I hZ hZc q‖ ≤
    2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ I.εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) I.t 0 * (I.εW / I.εV') *
      Real.exp (-((I.κr - PolymerGrid.kappa2) * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  obtain ⟨c⟩ := id hq
  rw [createdR_eq 𝒱 hZ hZc hq c.f c.mem c.at_eq]
  exact (c.f.val_le 𝒱 hZ hZc).1 _ c.mem

/-- **The new term is holomorphic along the families of its domain.** -/
theorem createdR_differentiableOn (hGc : IsClosed G.mats) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {φ : V → PairOn (N := N) 𝒢.S (X.gs Z)} {W : Set V} (hW : IsOpen W) (hφ : DifferentiableOn ℂ (fun v => pairCoords 𝒢.S (φ v)) W)
    (hm : ∀ v ∈ W, φ v ∈ createdDom I Z ∧ φ v ∈ PairManifold 𝒢.S G (X.gs Z)) : DifferentiableOn ℂ (fun v => createdR 𝒱 I hZ hZc (φ v)) W := by
  intro v₀ hv₀
  obtain ⟨c⟩ := (hm v₀ hv₀).1
  obtain ⟨e, he, he₀, hev⟩ := exists_coords_family hGc (U := c.f.U) (c.f.rep c.z₀ c.mem).rep.real_mem hW (differentiableOn_innerPair hφ)
    (fun v hv => innerPair_mem_manifold hG (hm v hv).2) hv₀ (z₀ := innerC hG 𝒢.S (X.gs Z) (c.E c.z₀)) (fun b => (c.small b).le) ((c.fam _ c.mem).symm.trans c.at_eq)
  -- the coordinates of the chart
  obtain ⟨y, hy⟩ : ∃ y : V → Fin c.m → ℂ, y = fun v => c.E.symm (innerC hG 𝒢.S (X.gs Z) (e v) + (c.E c.z₀ - innerC hG 𝒢.S (X.gs Z) (c.E c.z₀))) := ⟨_, rfl⟩
  have hy₀ : y v₀ = c.z₀ := by
    rw [hy]
    show c.E.symm (innerC hG 𝒢.S (X.gs Z) (e v₀) + _) = _
    rw [he₀, innerC_innerC, add_sub_cancel, c.E.symm_apply_apply]
  have hya : AnalyticAt ℂ y v₀ := by
    rw [hy]
    exact (c.E.symm.toContinuousLinearMap.analyticAt _).comp ((((innerC hG 𝒢.S (X.gs Z)).analyticAt _).comp he).add analyticAt_const)
  have hyD : ∀ᶠ v in 𝓝 v₀, y v ∈ c.D := hya.continuousAt.eventually (by rw [hy₀]; exact c.f.isOpen.mem_nhds c.mem)
  have hval : AnalyticAt ℂ (fun v => c.f.val 𝒱 hZ hZc (y v)) v₀ :=
    AnalyticAt.comp_of_eq ((c.f.val_le 𝒱 hZ hZc).2 c.z₀ c.mem) hya hy₀
  refine (hval.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hyD, hev, hW.mem_nhds hv₀] with v h1 h2 h3
  refine createdR_eq 𝒱 hZ hZc (hm v h3).1 c.f h1 ?_
  have h4 : innerC hG 𝒢.S (X.gs Z) (c.E (y v)) = innerC hG 𝒢.S (X.gs Z) (e v) := by
    rw [hy]
    show innerC hG 𝒢.S (X.gs Z) (c.E (c.E.symm _)) = _
    rw [c.E.apply_symm_apply, map_add, map_sub, innerC_innerC, innerC_innerC, sub_self, add_zero]
  rw [c.fam _ h1, h4, ← innerPair_mkPair, h2, innerPair_innerPair]

end FluctStep

end WalkFamilies
end CoreLean

end
