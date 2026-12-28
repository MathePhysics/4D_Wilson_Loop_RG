module

public import CoreLean.WilsonLoop.Core.OuterFieldPair
public import CoreLean.WilsonLoop.Core.InnerSamePair

@[expose] public section

/-!
# The quadruple of a representative

Core, `lem:space-admissible`: a representative `(U, A', K, ψ, p)` of a pair gives the quadruple `q₁ = (𝐔, K, ψ, p'')`, where `p''` is `p` with the differences of
`D^*_UK + D_Uψ` and `D^*_𝐔K + D_𝐔ψ`, so that its second entry is that of the pair.

* `RepArgs.quad`, `RepArgs.quadCoord`: the quadruple and its coordinates over `U`; `RepArgs.pt_quadCoord`.
* `RepArgs.analyticAt_quadCoord`: the coordinates are holomorphic in the parameters.
* `RepArgs.Rel.sameOn_quad`: the quadruples of two representatives of related pairs have the same configuration and the same second entry, up to the transformation.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo WalkFamilies Lattices SeqDom GridMaps

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RepArgs

/-- The form `p''` of a representative. -/
def second (x : RepArgs N (SequenceAverages.N0 T) j) : Form1 N (SequenceAverages.N0 T) := fun μ z =>
  x.current (PairConcrete.aC T) μ z - (Ds2 (PairConcrete.aC T) (x.config (PairConcrete.aC T)) x.K μ z +
    D0 (PairConcrete.aC T) (x.config (PairConcrete.aC T)) x.ψ μ z)

/-- **The quadruple `q₁ = (𝐔, K, ψ, p'')`** of a representative. -/
def quad (x : RepArgs N (SequenceAverages.N0 T) j) : Quad T N := ⟨x.config (PairConcrete.aC T), x.K, x.ψ, x.second⟩

variable (hG : G.LieInput) in
/-- The coordinates of the quadruple over the gauge field. -/
def quadCoord (x : RepArgs N (SequenceAverages.N0 T) j) : QuadCoord hG (S := T) := projQC hG (x.A, x.K, x.ψ, x.second)

/-- The second entry of the quadruple is that of the pair. -/
theorem quad_J (x : RepArgs N (SequenceAverages.N0 T) j) (μ : Fin 4) (z : Site (SequenceAverages.N0 T)) : x.quad.J μ z = x.current (PairConcrete.aC T) μ z := by
  show Ds2 _ _ _ μ z + D0 _ _ _ μ z + (x.current (PairConcrete.aC T) μ z - _) = _
  exact add_sub_cancel _ _

variable (G) in
/-- The forms `A'` and `p` have their values in `𝔤^c`. -/
def LieForms (x : RepArgs N (SequenceAverages.N0 T) j) : Prop := (∀ μ z, x.A μ z ∈ G.lieC) ∧ ∀ μ z, x.p μ z ∈ G.lieC

variable {x x' : RepArgs N (SequenceAverages.N0 T) j}

theorem config_mem (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (hb : x.IsBase G) (hl : x.LieForms G) (μ : Fin 4) (z : Site (SequenceAverages.N0 T)) :
    x.config (PairConcrete.aC T) μ z ∈ G.complexified :=
  G.complexified.mul_mem (Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ (hl.1 μ z), rfl⟩) (hle (hb.U_mem μ z))

theorem lieCQuad (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (hb : x.IsBase G) (hl : x.LieForms G) : LieCQuad (S := T) G (x.A, x.K, x.ψ, x.second) := by
  refine ⟨hl.1, hb.K_mem, hb.ψ_mem, fun μ z => ?_⟩
  have h1 : ∀ {V : Config N (SequenceAverages.N0 T)}, (∀ μ z, V μ z ∈ G.complexified) →
      Ds2 (PairConcrete.aC T) V x.K μ z ∈ G.lieC ∧ D0 (PairConcrete.aC T) V x.ψ μ z ∈ G.lieC := fun hV =>
    ⟨CoreLean.WalkFamilies.Ds2_mem_lieC hG _ hV hb.K_mem μ z, WilsonLoop.D0_mem_lieC hG _ hV hb.ψ_mem μ z⟩
  obtain ⟨h2, h3⟩ := h1 fun μ z => hle (hb.U_mem μ z)
  obtain ⟨h4, h5⟩ := h1 (config_mem hG hle hb hl)
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem h2 h3) (hl.2 μ z)) ((G.lieCSubmodule hG).add_mem h4 h5)

/-- **The quadruple of the coordinates is the quadruple of the representative.** -/
theorem pt_quadCoord (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (hb : x.IsBase G) (hl : x.LieForms G) : CoreLean.WalkFamilies.pt hG x.U (x.quadCoord hG) = x.quad := by
  have h1 := liftQ_projQ hG (lieCQuad hG hle hb hl)
  unfold CoreLean.WalkFamilies.pt quadCoord
  rw [h1]
  rfl

theorem vOk_quad (hG : G.LieInput) (hle : G.carrier ≤ G.complexified) (hb : x.IsBase G) (hl : x.LieForms G) : VOk G x.quad :=
  ⟨config_mem hG hle hb hl, hb.skew⟩

section Coords

variable {hG : G.LieInput} {x₀ : RepArgs N (SequenceAverages.N0 T) j}

omit [NeZero N] in
theorem lieForms_ofCoords (z : RepCoords hG (SequenceAverages.N0 T) j) : (x₀.ofCoords z).LieForms G := ⟨fun μ y => (z.1 μ y).2, fun μ y => (z.2.1 μ y).2⟩

/-- The arguments of parameters over a base are a base. -/
theorem IsBase.ofCoords (h : x₀.IsBase G) (z : RepCoords hG (SequenceAverages.N0 T) j) : (x₀.ofCoords z).IsBase G := by
  refine ⟨h.U_mem, h.K_mem, h.ψ_mem, h.skew, fun y => G.complexified.mul_mem (Subgroup.subset_closure ⟨-Complex.I • (z.2.2.1 y : Mat),
    (G.lieCSubmodule hG).smul_mem _ (z.2.2.1 y).2, ?_⟩) (h.r_mem y)⟩
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The configuration of a representative is holomorphic in the coordinates. -/
theorem analyticAt_config {x₀ : RepArgs N (SequenceAverages.N0 T) j} (z₀ : RepCoords hG (SequenceAverages.N0 T) j) (μ : Fin 4)
    (y : Site (SequenceAverages.N0 T)) : AnalyticAt ℂ (fun z => (((x₀.ofCoords z).config (PairConcrete.aC T) μ y : GLN) : Mat)) z₀ := by
  have hA0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => z.1) z₀ := analyticAt_fst
  have hA : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => (z.1 μ y : Mat)) z₀ :=
    ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA0 μ) y)
  have h1 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat))) z₀ :=
    analyticAt_const.fun_smul (analyticAt_const.fun_smul hA)
  have h2 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => NormedSpace.exp (Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat)))) z₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h1
  exact h2.mul (analyticAt_const (v := (x₀.U μ y : Mat)))

/-- **The coordinates of the quadruple are holomorphic in the parameters.** -/
theorem analyticAt_quadCoord (z₀ : RepCoords hG (SequenceAverages.N0 T) j) : AnalyticAt ℂ (fun z => (x₀.ofCoords z).quadCoord hG) z₀ := by
  have hA0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => z.1) z₀ := analyticAt_fst
  have hp0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => z.2.1) z₀ := analyticAt_fst.comp analyticAt_snd
  have hA : ∀ μ y, AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => (z.1 μ y : Mat)) z₀ := fun μ y =>
    ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA0 μ) y)
  have hp : ∀ μ y, AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => (z.2.1 μ y : Mat)) z₀ := fun μ y =>
    ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp0 μ) y)
  have hU := analyticAt_config (T := T) (x₀ := x₀) z₀
  have hUi : ∀ μ y, AnalyticAt ℂ (fun z => ((((x₀.ofCoords z).config (PairConcrete.aC T) μ y)⁻¹ : GLN) : Mat)) z₀ := fun μ y => by
    have h1 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => -(Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat)))) z₀ :=
      (analyticAt_const.fun_smul (analyticAt_const.fun_smul (hA μ y))).neg
    have h2 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => NormedSpace.exp (-(Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat))))) z₀ :=
      (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h1
    refine ((analyticAt_const (v := (((x₀.U μ y)⁻¹ : GLN) : Mat))).mul h2).congr (Filter.Eventually.of_forall fun z => ?_)
    show _ = (((expU (Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat))) * x₀.U μ y)⁻¹ : GLN) : Mat)
    rw [mul_inv_rev, expU_inv, Units.val_mul, expU_val]
    rfl
  have hs : AnalyticAt ℂ (fun z => (x₀.ofCoords z).second) z₀ := by
    refine AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_
    have h1 : AnalyticAt ℂ (fun z => Ds2 (PairConcrete.aC T) ((x₀.ofCoords z).config (PairConcrete.aC T)) x₀.K μ y) z₀ :=
      RetainedSmallField.Ds2_family_analyticAt _ _ (fun _ => x₀.K) hU (fun _ _ _ => analyticAt_const) μ y
    have h2 : AnalyticAt ℂ (fun z => D0 (PairConcrete.aC T) ((x₀.ofCoords z).config (PairConcrete.aC T)) x₀.ψ μ y) z₀ :=
      D0_family_analyticAt _ _ hU hUi (fun _ => x₀.ψ) (fun _ => analyticAt_const) μ y
    exact ((analyticAt_const (v := (Ds2 (PairConcrete.aC T) x₀.U x₀.K + D0 (PairConcrete.aC T) x₀.U x₀.ψ) μ y)).add (hp μ y)).sub (h1.add h2)
  exact ((projQC hG).analyticAt _).comp ((AnalyticAt.pi fun μ => AnalyticAt.pi fun y => hA μ y).prod (analyticAt_const.prod (analyticAt_const.prod hs)))

end Coords

/-! ### Related representatives -/

variable {Y D : Finset (Site (SequenceAverages.N0 T))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 T))}
  {u s : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
theorem Rel.quad_U (h : x.Rel (PairConcrete.aC T) Y D Rb u s x') {μ : Fin 4} {z : Site (SequenceAverages.N0 T)} (h1 : z ∈ D) (h2 : z + unit _ μ ∈ D) :
    x'.quad.U μ z = (x.quad.gauge u).U μ z := h.U (μ, z) (mem_bondsIn.2 ⟨h1, h2⟩)

/-- The second entries agree at the interior bonds of the sets of sites of `D`. -/
theorem Rel.quad_J (h : x.Rel (PairConcrete.aC T) Y D Rb u s x') {D' : Set (Site (SequenceAverages.N0 T))} (hD : ∀ z ∈ D', z ∈ D) :
    JAgree D' (x.quad.gauge u) x'.quad := fun μ z hz => by
  have hb : (μ, z) ∈ innerBondsIn D := mem_innerBondsIn.2 fun ν hν => by
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hz ν hν
    exact ⟨plaqCorners_subset_iff.2 ⟨hD _ a1, hD _ a2, hD _ a3, hD _ a4⟩, plaqCorners_subset_iff.2 ⟨hD _ b1, hD _ b2, hD _ b3, hD _ b4⟩⟩
  rw [RepArgs.quad_J, J_gauge]
  refine (h.J (μ, z) hb).trans ?_
  show _ = Ad (u z) (x.quad.J μ z)
  rw [RepArgs.quad_J]

end RepArgs

end CoreLean.WilsonLoop

end
