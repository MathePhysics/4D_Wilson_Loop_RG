module

public import CoreLean.NearTheta
public import CoreLean.WilsonLoop.Lattice.Glue
public import CoreLean.RealWalkFamiliesII
public import CoreLean.SecondEntry12
public import CoreLean.SecondEntry24
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

@[expose] public section

/-! # `lem:second-entry`, SE25: `lem:second-entry`(iii), second part: openness and holomorphy

Fix a gauge field `U₀` (values in `G^c`) and a family with the property (i) at the quadruples of the core
(`VOk`). For `𝔤^c`-valued `(A', 𝐉)` (`PairCoord`) let `𝐔(A') = e^{ia₀A'}U₀` and
`Ψ(A', 𝐉) = (A', K₀, ψ₀, 𝐉 - D^*_{𝐔(A')}K₀ - D_{𝐔(A')}ψ₀)` for fixed `𝔤^c`-valued `K₀` (antisymmetric) and `ψ₀`: the
quadruple `Ψ(A', 𝐉)` has the configuration `𝐔(A')` and the second entry `𝐉` (`quadPsi_J`), its entries are in `𝔤^c`
(`lieCQuad_psi`, the differences preserving `𝔤^c`), and it depends holomorphically on `(A', 𝐉)` (`psi_analyticAt`). At
a point `z₀` where it is admissible, it is admissible nearby (`IsLocalDomains`, finitely many local domains), so the
set of the pairs with a representing quadruple contains a neighbourhood of `z₀`, and there the value of the term at
the pair is `K_ι(Ψ(A', 𝐉))` (`pairTerm_eq`); `K_ι` is holomorphic in the `𝔤^c`-valued coordinates of the quadruple
(`(W2)`, along the inclusion of these coordinates), and the composite is holomorphic (`pairTerm_analyticAt`). This is
the argument of the proof of the lemma: the map `(A', K, ψ, p) ↦ (A', D^*_𝐔K + D_𝐔ψ + p)` has the holomorphic section
`Ψ` through every admissible quadruple.
-/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps LatticePaths SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

section Membership

variable {n : ℕ} [NeZero n]

include hG

omit [NeZero N] in
/-- The forward difference of a `𝔤^c`-valued function along a `G^c`-valued configuration is `𝔤^c`-valued. -/
lemma Dfw_mem_lieC (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {f : Form0 N n}
    (hf : ∀ x, f x ∈ G.lieC) (μ : Fin 4) (x : Site n) : Dfw a U μ f x ∈ G.lieC := by
  have h1 : Ad (U μ x) (f (x + unit n μ)) ∈ G.lieC := GaugeGroup.Ad_mem_lieC hG (hU μ x) (hf _)
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem h1 (hf x))

omit [NeZero N] in
/-- The backward difference of a `𝔤^c`-valued function along a `G^c`-valued configuration is `𝔤^c`-valued. -/
lemma Dbw_mem_lieC (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {f : Form0 N n}
    (hf : ∀ x, f x ∈ G.lieC) (μ : Fin 4) (x : Site n) : Dbw a U μ f x ∈ G.lieC := by
  rw [Dbw_eq_neg_Ad]
  exact (G.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hU μ _)) (Dfw_mem_lieC hG a hU hf μ _))

omit [NeZero N] in
lemma Ds2_mem_lieC (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {K : Form2 N n}
    (hK : ∀ μ ν x, K μ ν x ∈ G.lieC) (μ : Fin 4) (x : Site n) : Ds2 a U K μ x ∈ G.lieC := by
  show (∑ ν, if ν ≠ μ then Dbw a U ν (K ν μ) x else 0) ∈ G.lieC
  refine (G.lieCSubmodule hG).sum_mem fun ν _ => ?_
  split_ifs
  · exact Dbw_mem_lieC hG a hU (hK ν μ) ν x
  · exact (G.lieCSubmodule hG).zero_mem

end Membership

/-- The `𝔤^c`-valued functions on a finite set, with the inclusion into the matrix-valued ones. -/
def liftC (ι : Type*) : (ι → G.lieCSubmodule hG) →L[ℂ] (ι → Mat) :=
  ContinuousLinearMap.pi fun i => (G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj i)

/-- A continuous linear projection of the matrices onto `𝔤^c`. -/
def projC : Mat →L[ℂ] G.lieCSubmodule hG :=
  LinearMap.toContinuousLinearMap
    (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (G.lieCSubmodule hG)).choose_spec)

lemma projC_of_mem {X : Mat} (hX : X ∈ G.lieC) : ((projC hG X : G.lieCSubmodule hG) : Mat) = X := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (G.lieCSubmodule hG)).choose_spec ⟨X, hX⟩
  exact congrArg Subtype.val this

/-- The projection of matrix-valued functions onto the `𝔤^c`-valued ones. -/
def projCPi (ι : Type*) : (ι → Mat) →L[ℂ] (ι → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun i => (projC hG).comp (ContinuousLinearMap.proj i)

/-- **The `𝔤^c`-valued pairs** `(A', 𝐉)`. -/
abbrev PairCoord := (Fin 4 → Fine → G.lieCSubmodule hG) × (Fin 4 → Fine → G.lieCSubmodule hG)

/-- **The `𝔤^c`-valued coordinates of the quadruples** `(A', K, ψ, p)`. -/
abbrev QuadCoord := (Fin 4 → Fine → G.lieCSubmodule hG) × (Fin 4 → Fin 4 → Fine → G.lieCSubmodule hG) ×
  (Fine → G.lieCSubmodule hG) × (Fin 4 → Fine → G.lieCSubmodule hG)

/-- The inclusion of a function of `Fin 4 × Fine`. -/
def lift1 : (Fin 4 → Fine → G.lieCSubmodule hG) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  ContinuousLinearMap.pi fun μ => (liftC hG Fine).comp (ContinuousLinearMap.proj μ)

def lift2 : (Fin 4 → Fin 4 → Fine → G.lieCSubmodule hG) →L[ℂ] Form2 N (SequenceAverages.N0 S) :=
  ContinuousLinearMap.pi fun μ => (lift1 hG).comp (ContinuousLinearMap.proj μ)

/-- **The inclusion of the `𝔤^c`-valued coordinates.** -/
def liftQ : QuadCoord hG (S := S) →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
  (lift1 hG).prodMap ((lift2 hG).prodMap ((liftC hG Fine).prodMap (lift1 hG)))

def proj1 : Form1 N (SequenceAverages.N0 S) →L[ℂ] (Fin 4 → Fine → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun μ => (projCPi hG Fine).comp (ContinuousLinearMap.proj μ)

def proj2 : Form2 N (SequenceAverages.N0 S) →L[ℂ] (Fin 4 → Fin 4 → Fine → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun μ => (proj1 hG).comp (ContinuousLinearMap.proj μ)

/-- **The projection onto the `𝔤^c`-valued coordinates.** -/
def projQC : (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)) →L[ℂ] QuadCoord hG (S := S) :=
  (proj1 hG).prodMap ((proj2 hG).prodMap ((projCPi hG Fine).prodMap (proj1 hG)))

/-- On `𝔤^c`-valued coordinates the projection is a left inverse of the inclusion. -/
lemma liftQ_projQ {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v) :
    liftQ hG (projQC hG v) = v := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine Prod.ext (funext fun μ => funext fun x => projC_of_mem hG (h1 μ x)) (Prod.ext
    (funext fun μ => funext fun ν => funext fun x => projC_of_mem hG (h2 μ ν x)) (Prod.ext
      (funext fun x => projC_of_mem hG (h3 x)) (funext fun μ => funext fun x => projC_of_mem hG (h4 μ x))))

lemma lieCQuad_liftQ (w : QuadCoord hG (S := S)) : LieCQuad G (liftQ hG w) :=
  ⟨fun μ x => (w.1 μ x).2, fun μ ν x => (w.2.1 μ ν x).2, fun x => (w.2.2.1 x).2, fun μ x => (w.2.2.2 μ x).2⟩

variable (U₀ : Config N (SequenceAverages.N0 S)) (K₀ : Form2 N (SequenceAverages.N0 S))
  (ψ₀ : Form0 N (SequenceAverages.N0 S))

/-- **The configuration of a pair**: `𝐔(A') = e^{ia₀A'}U₀`. -/
def cfgOf (z : PairCoord hG (S := S)) : Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC U₀ (((SequenceAverages.a0 S : ℝ) : ℂ) • lift1 hG z.1)

/-- **The section through `(K₀, ψ₀)`**: `Ψ(A', 𝐉) = (A', K₀, ψ₀, 𝐉 - D^*_𝐔K₀ - D_𝐔ψ₀)`. -/
def quadPsi (z : PairCoord hG (S := S)) : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
  (lift1 hG z.1, K₀, ψ₀, lift1 hG z.2 - Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ -
    D0 (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀)

omit [NeZero N] in
lemma quadPsi_U (z : PairCoord hG (S := S)) : (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z)).U = cfgOf hG U₀ z := rfl

omit [NeZero N] in
/-- **The second entry of `Ψ(A', 𝐉)` is `𝐉`.** -/
lemma quadPsi_J (z : PairCoord hG (S := S)) : (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z)).J = lift1 hG z.2 := by
  show Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ + D0 (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀ +
    (lift1 hG z.2 - Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ - D0 (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀) = _
  abel

/-- The configuration of a pair has its values in `G^c`. -/
lemma cfgOf_mem (hU₀ : ∀ μ x, U₀ μ x ∈ G.complexified) (z : PairCoord hG (S := S)) (μ : Fin 4) (x : Fine) :
    cfgOf hG U₀ z μ x ∈ G.complexified := by
  show expU (Complex.I • (((SequenceAverages.a0 S : ℝ) : ℂ) • lift1 hG z.1) μ x) * U₀ μ x ∈ _
  refine G.complexified.mul_mem ?_ (hU₀ μ x)
  have e : Complex.I • (((SequenceAverages.a0 S : ℝ) : ℂ) • lift1 hG z.1) μ x =
      (Complex.I * PairConcrete.aC S) • ((z.1 μ x : G.lieCSubmodule hG) : Mat) := by
    rw [mul_smul]; rfl
  rw [e]
  exact RetainedSmallField.expU_aC_mem_complexified hG S (z.1 μ x).2

/-- **The entries of `Ψ(A', 𝐉)` are in `𝔤^c`.** -/
lemma lieCQuad_psi (hU₀ : ∀ μ x, U₀ μ x ∈ G.complexified) (hK₀ : ∀ μ ν x, K₀ μ ν x ∈ G.lieC)
    (hψ₀ : ∀ x, ψ₀ x ∈ G.lieC) (z : PairCoord hG (S := S)) : LieCQuad G (quadPsi hG U₀ K₀ ψ₀ z) := by
  have hU := cfgOf_mem hG U₀ hU₀ z
  refine ⟨fun μ x => (z.1 μ x).2, hK₀, hψ₀, fun μ x => ?_⟩
  show (z.2 μ x : Mat) - Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ μ x -
    Dfw (PairConcrete.aC S) (cfgOf hG U₀ z) μ ψ₀ x ∈ G.lieC
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (z.2 μ x).2
    (Ds2_mem_lieC hG _ hU hK₀ μ x)) (Dfw_mem_lieC hG _ hU hψ₀ μ x)

/-- **`Ψ` is holomorphic.** -/
lemma psi_analyticAt (z₀ : PairCoord hG (S := S)) : AnalyticAt ℂ (quadPsi hG U₀ K₀ ψ₀) z₀ := by
  have hB : AnalyticAt ℂ (fun z : PairCoord hG (S := S) => ((SequenceAverages.a0 S : ℝ) : ℂ) • lift1 hG z.1) z₀ :=
    ((((SequenceAverages.a0 S : ℝ) : ℂ) • (lift1 hG).comp (ContinuousLinearMap.fst ℂ _ _))).analyticAt z₀
  have hU : ∀ μ x, AnalyticAt ℂ (fun z => (cfgOf hG U₀ z μ x : Mat)) z₀ := fun μ x =>
    (RelativeAverage.moveC_analyticAt U₀ _ μ x).comp hB
  have hcur := current_generic_analyticAt (PairConcrete.aC S) hU K₀ ψ₀ 0
  have h1 : AnalyticAt ℂ (fun z : PairCoord hG (S := S) => lift1 hG z.1) z₀ :=
    ((lift1 hG).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt z₀
  have h2 : AnalyticAt ℂ (fun z : PairCoord hG (S := S) => lift1 hG z.2) z₀ :=
    ((lift1 hG).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt z₀
  have h4 : AnalyticAt ℂ (fun z => lift1 hG z.2 - Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ -
      D0 (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀) z₀ := by
    have e : (fun z => lift1 hG z.2 - Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ -
        D0 (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀) = fun z => lift1 hG z.2 -
          (Ds2 (PairConcrete.aC S) (cfgOf hG U₀ z) K₀ + D0L (PairConcrete.aC S) (cfgOf hG U₀ z) ψ₀ + 0) := by
      funext z
      simp only [add_zero, sub_sub]
      rfl
    rw [e]
    exact h2.sub hcur
  exact h1.prod (analyticAt_const.prod (analyticAt_const.prod h4))

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

/-- **Admissibility of `Ψ(A', 𝐉)` near a point where it holds.** -/
lemma eventually_admissible_psi (hloc : IsLocalDomains G 𝔔) (hU₀ : ∀ μ x, U₀ μ x ∈ G.complexified)
    (hK₀ : ∀ μ ν x, K₀ μ ν x ∈ G.lieC) (hψ₀ : ∀ x, ψ₀ x ∈ G.lieC) {Y : Set Fine} (z₀ : PairCoord hG (S := S))
    (hadm : Admissible hD RW 𝔔 Y (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z₀))) :
    ∀ᶠ z in 𝓝 z₀, Admissible hD RW 𝔔 Y (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z)) := by
  have hcont : ContinuousAt (quadPsi hG U₀ K₀ ψ₀) z₀ := (psi_analyticAt hG U₀ K₀ ψ₀ z₀).continuousAt
  have hall : ∀ᶠ z in 𝓝 z₀, ∀ (q : Cube S hM hR) (r : Fin (RW + 1)), (toDomainsDirichlet S hM hR hD).InD q →
      enl q ((r : ℕ) + 9) ⊆ Y → Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z) ∈ 𝔔 q r := by
    refine Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun r => ?_
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q ∧ enl q ((r : ℕ) + 9) ⊆ Y
    · have hmem := hadm q r hq.1 (Nat.lt_succ_iff.mp r.2) hq.2
      have hev := hloc.2 q r U₀ _ (lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ z₀) hmem
      filter_upwards [hcont.eventually hev] with z hz _ _
      exact hz (lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ z)
    · exact Filter.Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ hq
  filter_upwards [hall] with z hz q r hq hr hsub
  exact hz q ⟨r, Nat.lt_succ_of_le hr⟩ hq hsub

/-- **`lem:second-entry`(iii), second part.** For a family with the property (i) at the quadruples of the core and
with the holomorphy `(W2)` on local domains, at a fixed gauge field `U₀`: the `𝔤^c`-valued pairs `(A', 𝐉)` near a
point `z₀` at which `Ψ(z₀)` is admissible have representing quadruples, and the value of the term at the pair
`(e^{ia₀A'}U₀, 𝐉)` is holomorphic in `(A', 𝐉)` at `z₀`. -/
theorem pairTerm_analyticAt {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {B : ℝ} {p : ℤ}
    {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hfam : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hK : SEProper 𝔔 (VOk G) ω K) (hloc : IsLocalDomains G 𝔔)
    (ι : I) (hU₀ : ∀ μ x, U₀ μ x ∈ G.complexified) (hK₀ : ∀ μ ν x, K₀ μ ν x ∈ G.lieC)
    (hK₀a : ∀ μ ν x, K₀ ν μ x = -K₀ μ ν x) (hψ₀ : ∀ x, ψ₀ x ∈ G.lieC) (z₀ : PairCoord hG (S := S))
    (hadm : Admissible hD RW 𝔔 (ω ι).X (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z₀))) :
    (∀ᶠ z in 𝓝 z₀, ∃ Φ, PairRep (hD := hD) (RW := RW) 𝔔 (VOk G) (ω ι).X (cfgOf hG U₀ z) (lift1 hG z.2) Φ) ∧
      AnalyticAt ℂ (fun z => pairTerm 𝔔 (VOk G) ω K ι (cfgOf hG U₀ z) (lift1 hG z.2)) z₀ := by
  have hev := eventually_admissible_psi hG U₀ K₀ ψ₀ hloc hU₀ hK₀ hψ₀ z₀ hadm
  have hOk : ∀ z, VOk G (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z)) := fun z =>
    ⟨cfgOf_mem hG U₀ hU₀ z, hK₀a⟩
  refine ⟨hev.mono fun z hz => ⟨_, hOk z, hz, quadPsi_U hG U₀ K₀ ψ₀ z,
    fun μ x _ => by rw [quadPsi_J]⟩, ?_⟩
  -- the term along the section
  have hcomp : AnalyticAt ℂ (fun z => K ι (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z))) z₀ := by
    let v₀ := quadPsi hG U₀ K₀ ψ₀ z₀
    let w : PairCoord hG (S := S) → QuadCoord hG (S := S) := fun z => projQC hG (quadPsi hG U₀ K₀ ψ₀ z - v₀)
    have hw : AnalyticAt ℂ w z₀ :=
      (projQC hG).analyticAt _ |>.comp ((psi_analyticAt hG U₀ K₀ ψ₀ z₀).sub analyticAt_const)
    have hw0 : w z₀ = 0 := by simp [w, v₀]
    have hlie₀ := lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ z₀
    have hF : AnalyticAt ℂ (fun w' => K ι (Quad.move U₀ (v₀ + liftQ hG w'))) 0 :=
      hfam.holo ι U₀ v₀ (liftQ hG) (fun w' => lieCQuad_add hG hlie₀ (lieCQuad_liftQ hG w')) hadm
    have hFw : AnalyticAt ℂ (fun z => K ι (Quad.move U₀ (v₀ + liftQ hG (w z)))) z₀ :=
      hF.comp_of_eq hw hw0
    refine hFw.congr (Filter.Eventually.of_forall fun z => ?_)
    show K ι (Quad.move U₀ (v₀ + liftQ hG (w z))) = K ι (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z))
    rw [liftQ_projQ hG (lieCQuad_sub hG (lieCQuad_psi hG U₀ K₀ ψ₀ hU₀ hK₀ hψ₀ z) hlie₀), add_sub_cancel]
  refine hcomp.congr (hev.mono fun z hz => ?_)
  show K ι (Quad.move U₀ (quadPsi hG U₀ K₀ ψ₀ z)) = pairTerm 𝔔 (VOk G) ω K ι (cfgOf hG U₀ z) (lift1 hG z.2)
  rw [← quadPsi_U hG U₀ K₀ ψ₀ z, ← quadPsi_J hG U₀ K₀ ψ₀ z]
  exact (pairTerm_eq hK ι (hOk z) hz).symm

end WalkFamilies
end CoreLean
