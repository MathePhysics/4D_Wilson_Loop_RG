module

public import CoreLean.ParamCanonical
public import CoreLean.WilsonLoop.Core.ParameterFamilySecondEntry
public import CoreLean.WilsonLoop.Core.ParameterFieldHolomorphic

/-!
# The fields with a source along a holomorphic family

The function with a source `𝓗_𝔧(s; 𝔟)` is holomorphic in the parameters, in the data, in the source, and in the pair (Core `prop:parameter-field`(iii), (vii)). Here all of them depend on a point `e` of a complex normed space.

## Main statements

* `ParameterFamilies.analyticAt_sourceSolution`: **the function with a source along a family**, for a fixed set of cubes, with the smallness of the source near the point.

## References

* Core `def:chain-fields`, `prop:parameter-field`, `prop:chain-membership`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : 𝓔 → Tor (ellT T.L T.mT) → ℂ} {Φ : 𝓔 → Quad T N} {𝔧 : 𝓔 → Form1 N (SequenceAverages.N0 T)} {𝔟 : 𝓔 → LBond T → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}

local notation "Q4" => Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)

/-- **A holomorphic family of quadruples is a family of moves of its member at `e₀`** (Core `prop:parameter-field`(ii), (iii)), by a holomorphic function with values in the finite-dimensional space of the quadruples of the proposition. Each move is a quadruple of the proposition at the parameters at which the member is one. -/
theorem exists_analyticAt_lieQuads [CompactSpace G.carrier]
    (hlie : ∀ᶠ e in 𝓝 e₀, LieCQuad (S := T) G (0, (Φ e).K, (Φ e).ψ, (Φ e).p) ∧ ∀ μ ν x, (Φ e).K μ ν x = -(Φ e).K ν μ x)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀) :
    ∃ w : 𝓔 → lieQuads (T := T) hG, AnalyticAt ℂ w e₀ ∧ w e₀ = 0 ∧ ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) : Q4) ∈ lieQuads (T := T) hG ∧
      ∀ᶠ e in 𝓝 e₀, (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) + (w e : Q4))) (YSigma (S := T) m n Yc σ) ∧
        ∀ t : Tor (ellT T.L T.mT) → ℂ, E.IsDefinedAt Yc σ t (Φ e) → E.IsDefinedAt Yc σ t (Quad.move (S := T) (Φ e₀).U ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) + (w e : Q4))) := by
  obtain ⟨v, hva, hv₀, hv⟩ : ∃ v : 𝓔 → Q4, AnalyticAt ℂ v e₀ ∧ v e₀ = (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) ∧ ∀ᶠ e in 𝓝 e₀, LieCQuad (S := T) G (v e) ∧ (∀ μ ν x, (v e).2.1 μ ν x = -(v e).2.1 ν μ x) ∧ (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U (v e)) (YSigma (S := T) m n Yc σ) :=
    exists_analyticAt_move (G := G) (Φ := Φ) (e₀ := e₀) (Y := YSigma (S := T) m n Yc σ) (hlie.mono fun _ h ↦ h.1) (hlie.mono fun _ h ↦ h.2) hU hUa hKa hψa hpa
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ Q4, V = lieQuads (T := T) hG := ⟨_, rfl⟩
  have memV {w : Q4} : w ∈ V ↔ LieCQuad (S := T) G w ∧ ∀ μ ν x, w.2.1 μ ν x = -w.2.1 ν μ x := by
    rw [hV]
    exact Iff.rfl
  rw [← hV]
  have hV₀ : ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) : Q4) ∈ V := memV.2 hlie.self_of_nhds
  rw [← hv₀] at hV₀ ⊢
  obtain ⟨π, hπ⟩ : ∃ π : Q4 →ₗ[ℂ] V, π ∘ₗ V.subtype = LinearMap.id := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  refine ⟨fun e ↦ LinearMap.toContinuousLinearMap π (v e - v e₀), ((LinearMap.toContinuousLinearMap π).analyticAt _).comp (hva.fun_sub analyticAt_const), by simp only [sub_self, map_zero], hV₀, ?_⟩
  filter_upwards [hv] with e he
  have h₁ : v e - v e₀ ∈ V := V.sub_mem (memV.2 ⟨he.1, he.2.1⟩) hV₀
  have h₂ : LinearMap.toContinuousLinearMap π (v e - v e₀) = ⟨v e - v e₀, h₁⟩ := LinearMap.congr_fun hπ ⟨v e - v e₀, h₁⟩
  have h₃ : v e₀ + ((⟨v e - v e₀, h₁⟩ : V) : Q4) = v e := add_sub_cancel (v e₀) (v e)
  rw [h₂, h₃]
  exact ⟨he.2.2, fun t hde ↦
    { cells := hde.cells
      norm_lt := hde.norm_lt
      lie := ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, he.1.2.1, he.1.2.2.1, he.1.2.2.2⟩
      skew := he.2.1
      adm := admissible_QXT_eqOn G E.ccube E.cE E.RX E.γ E.β hde.adm he.2.2.symm }⟩

/-- **The norm of a field on `Z(σ)` reads the configuration on `Y(σ)` only**, as an inequality between two configurations which agree there. -/
theorem landauFieldNorm_le_of_eqOn {Φ Φ' : Quad T N} (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ)) (A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) :
    landauFieldNorm Φ.U (fun _ ↦ 1) A.val ≤ landauFieldNorm Φ'.U (fun _ ↦ 1) A.val := by
  have hA : formP (region T m n Yc σ) A.val = A.val := by
    funext μ x
    unfold formP
    split
    · rfl
    · next hx => exact (by_contra fun hne ↦ hx (zSigma_subset_region (space_ne_zero_mem A (Ne.symm hne))))
  have h₁ : landauFieldNorm Φ.U (fun _ ↦ 1) (formP (region T m n Yc σ) A.val) ≤ landauFieldNorm Φ'.U (fun _ ↦ 1) A.val :=
    landauFieldNorm_formP_le (hD := E.hD) (RW := E.RW) (C := region T m n Yc σ) (fun _ _ _ _ h ↦ Or.inl h) (fun x i hx hx' ↦ (hΦ.2.1 i x hx hx').1) A
  rwa [hA] at h₁

/-- **The source term `G̃(s)𝔧` along a holomorphic family** (Core `prop:parameter-field`(ii)): if near `e₀` the quadruple and the parameters are those of the proposition, and if they and the source are holomorphic at `e₀` where the operator reads them, then the source term is holomorphic at `e₀`. -/
theorem analyticAt_force [CompactSpace G.carrier]
    (h : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e))
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (h𝔧a : ∀ μ x, T.ef x ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀) :
    AnalyticAt ℂ (fun e ↦ E.force Yc σ (s e) (Φ e) (𝔧 e)) e₀ := by
  classical
  have h₀ : E.IsDefinedAt Yc σ (s e₀) (Φ e₀) := h.self_of_nhds
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Q4, v₀ = (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ Q4, V = lieQuads (T := T) hG := ⟨_, rfl⟩
  have memV {w : Q4} : w ∈ V ↔ LieCQuad (S := T) G w ∧ ∀ μ ν x, w.2.1 μ ν x = -w.2.1 ν μ x := by
    rw [hV]
    exact Iff.rfl
  obtain ⟨w, hwa, hw₀, hV₀, hwΦ⟩ : ∃ w : 𝓔 → V, AnalyticAt ℂ w e₀ ∧ w e₀ = 0 ∧ v₀ ∈ V ∧ ∀ᶠ e in 𝓝 e₀, (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e))) (YSigma (S := T) m n Yc σ) ∧
      ∀ t : Tor (ellT T.L T.mT) → ℂ, E.IsDefinedAt Yc σ t (Φ e) → E.IsDefinedAt Yc σ t (Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e))) := by
    rw [hv₀, hV]
    exact exists_analyticAt_lieQuads (E := E) (Yc := Yc) (σ := σ) (Φ := Φ) (e₀ := e₀) (h.mono fun _ h ↦ ⟨h.lie, h.skew⟩) hU hUa hKa hψa hpa
  have hΦ₀ : Quad.move (S := T) (Φ e₀).U v₀ = Φ e₀ := by rw [hv₀, Quad.move_zero_eq]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : 𝓔 → Quad T N, Ψ = fun e ↦ Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e)) := ⟨_, rfl⟩
  -- the operators at the point
  have hc := E.pf Yc σ h₀.cells (Φ e₀).U (fun c ↦ s e₀ c) v₀ (memV.1 hV₀).1 (memV.1 hV₀).2
  rw [hΦ₀] at hc
  obtain ⟨⟨-, -, -, -, -, -, hop⟩, -⟩ := hc h₀.adm fun c ↦ h₀.norm_lt c c.prop
  -- the source cut to the region
  obtain ⟨𝔧', h𝔧'⟩ : ∃ 𝔧' : 𝓔 → Form1 N (SequenceAverages.N0 T), 𝔧' = fun e μ x ↦ if T.ef x ∈ region T m n Yc σ then 𝔧 e μ x else 0 := ⟨_, rfl⟩
  have h𝔧e (e : 𝓔) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ region T m n Yc σ) : 𝔧 e μ x = 𝔧' e μ x := by
    rw [h𝔧']
    exact (ite_eq_left hx).symm
  have h𝔧'a : AnalyticAt ℂ 𝔧' e₀ := by
    refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_
    rw [h𝔧']
    by_cases hx : T.ef x ∈ region T m n Yc σ
    · simp only [hx, ↓reduceIte]
      exact h𝔧a μ x hx
    · simp only [hx, ↓reduceIte]
      exact analyticAt_const
  -- the source term
  obtain ⟨g, hg⟩ : ∃ g : 𝓔 → retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ), g = fun e ↦ LinearMap.toContinuousLinearMap (retainedTripleCompress hG (ZSigma E.hD m n Yc σ)) (𝔧' e) := ⟨_, rfl⟩
  have hga : AnalyticAt ℂ g e₀ := by
    rw [hg]
    exact ((LinearMap.toContinuousLinearMap (retainedTripleCompress hG (ZSigma E.hD m n Yc σ))).analyticAt _).comp h𝔧'a
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)))) ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)), b = Module.finBasis ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) := ⟨_, rfl⟩
  have hpar : AnalyticAt ℂ (fun e ↦ ((fun c : σ ↦ s e c - s e₀ c, w e) : (σ → ℂ) × V)) e₀ := AnalyticAt.prod (AnalyticAt.pi fun c : σ ↦ (hs c c.2).fun_sub analyticAt_const) hwa
  have hpar₀ : ((fun c : σ ↦ s e₀ c - s e₀ c, w e₀) : (σ → ℂ) × V) = 0 := by
    rw [hw₀]
    simp only [sub_self]
    rfl
  obtain ⟨op, hopd⟩ : ∃ op : (σ → ℂ) × V → RetainedTripleSetOperators (S := T) hG (ZSigma E.hD m n Yc σ), op = fun w ↦ paramTripleOps hG (ZSigma E.hD m n Yc σ) m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT
      (extendParam σ ((fun c : σ ↦ s e₀ c) + w.1)) (Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL w.2)) := ⟨_, rfl⟩
  have hope (e : 𝓔) : op (fun c : σ ↦ s e c - s e₀ c, w e) = E.operators Yc σ (s e) (Ψ e) := by
    have h₁ : ((fun c : σ ↦ s e₀ c) + fun c : σ ↦ s e c - s e₀ c) = fun c : σ ↦ s e c := funext fun c ↦ add_sub_cancel (s e₀ c) (s e c)
    rw [hopd, hΨ]
    beta_reduce
    rw [h₁]
    rfl
  have hgreen (i : Fin (Module.finrank ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)))) : AnalyticAt ℂ (fun e ↦ (E.operators Yc σ (s e) (Ψ e)).green (b i)) e₀ := by
    have h₁ : AnalyticAt ℂ (fun w : (σ → ℂ) × V ↦ (op w).green (b i)) 0 := by
      rw [hopd]
      exact (hop ((σ → ℂ) × V) (ContinuousLinearMap.fst ℂ (σ → ℂ) V) (V.subtypeL.comp (ContinuousLinearMap.snd ℂ (σ → ℂ) V)) fun w ↦ (memV.1 (V.add_mem hV₀ w.2.2)).1).2.2 (b i)
    have h₂ : AnalyticAt ℂ ((fun w : (σ → ℂ) × V ↦ (op w).green (b i)) ∘ fun e ↦ ((fun c : σ ↦ s e c - s e₀ c, w e) : (σ → ℂ) × V)) e₀ :=
      AnalyticAt.comp_of_eq (g := fun w : (σ → ℂ) × V ↦ (op w).green (b i)) (f := fun e ↦ ((fun c : σ ↦ s e c - s e₀ c, w e) : (σ → ℂ) × V)) (x := e₀) (y := 0) h₁ hpar hpar₀
    refine h₂.congr (.of_forall fun e ↦ ?_)
    change (op (fun c : σ ↦ s e c - s e₀ c, w e)).green (b i) = (E.operators Yc σ (s e) (Ψ e)).green (b i)
    rw [hope e]
  obtain ⟨𝔣, h𝔣⟩ : ∃ 𝔣 : 𝓔 → retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ), 𝔣 = fun e ↦ E.force Yc σ (s e) (Ψ e) (𝔧' e) := ⟨_, rfl⟩
  have h𝔣a : AnalyticAt ℂ 𝔣 e₀ := by
    have h₁ : AnalyticAt ℂ (fun e ↦ ∑ i, LinearMap.toContinuousLinearMap (b.coord i) (g e) • (E.operators Yc σ (s e) (Ψ e)).green (b i)) e₀ :=
      Finset.analyticAt_fun_sum _ fun i _ ↦ (((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp hga).fun_smul (hgreen i)
    refine h₁.congr (.of_forall fun e ↦ ?_)
    have h₂ : 𝔣 e = (E.operators Yc σ (s e) (Ψ e)).green (g e) := by
      rw [h𝔣, hg]
      rfl
    rw [h₂]
    conv_rhs => rw [← b.sum_repr (g e), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  refine h𝔣a.congr ?_
  filter_upwards [h, hwΦ] with e hde he
  rw [h𝔣, hΨ]
  exact (force_congr (E := E) (Yc := Yc) (σ := σ) (s := s e) (s' := s e) (Φ := Φ e) (Φ' := Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e))) (𝔧 := 𝔧 e) (𝔧' := 𝔧' e) hde (he.2 (s e) hde) he.1 (fun _ _ ↦ rfl) (h𝔧e e)).symm

/-- **The function `𝓗_𝔧(s; 𝔟)` along a holomorphic family** (Core `prop:parameter-field`(iii), (vii)): if near `e₀` the quadruple and the parameters are those of the proposition, if the data and the source are small at `e₀` with the factor `2`, and if all are holomorphic at `e₀` where the function reads them, then the data and the source are small near `e₀`, and the function is holomorphic at `e₀`. -/
theorem analyticAt_sourceSolution [CompactSpace G.carrier] (hc₁₂ : 0 < E.c₁₂)
    (h : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e))
    (h𝔟 : E.IsSmallSource Yc σ (s e₀) (Φ e₀) 2 (𝔧 e₀) (𝔟 e₀))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 e c ∈ G.lieC)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (h𝔧a : ∀ μ x, T.ef x ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    (∀ᶠ e in 𝓝 e₀, E.IsSmallSource Yc σ (s e) (Φ e) 1 (𝔧 e) (𝔟 e)) ∧ AnalyticAt ℂ (fun e ↦ (E.sourceSolution Yc σ (s e) (Φ e) (𝔧 e) (𝔟 e)).val) e₀ := by
  classical
  have h₀ : E.IsDefinedAt Yc σ (s e₀) (Φ e₀) := h.self_of_nhds
  have h𝔣a : AnalyticAt ℂ (fun e ↦ E.force Yc σ (s e) (Φ e) (𝔧 e)) e₀ := analyticAt_force (E := E) (Yc := Yc) (σ := σ) (s := s) (Φ := Φ) (𝔧 := 𝔧) (e₀ := e₀) h hU hs hUa hKa hψa hpa h𝔧a
  obtain ⟨𝔣, h𝔣⟩ : ∃ 𝔣 : 𝓔 → retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ), 𝔣 = fun e ↦ E.force Yc σ (s e) (Φ e) (𝔧 e) := ⟨_, rfl⟩
  rw [← h𝔣] at h𝔣a
  have hf (e : 𝓔) : E.force Yc σ (s e) (Φ e) (𝔧 e) = 𝔣 e := by rw [h𝔣]
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Q4, v₀ = (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ Q4, V = lieQuads (T := T) hG := ⟨_, rfl⟩
  have memV {w : Q4} : w ∈ V ↔ LieCQuad (S := T) G w ∧ ∀ μ ν x, w.2.1 μ ν x = -w.2.1 ν μ x := by
    rw [hV]
    exact Iff.rfl
  obtain ⟨w, hwa, hw₀, hV₀, hwΦ⟩ : ∃ w : 𝓔 → V, AnalyticAt ℂ w e₀ ∧ w e₀ = 0 ∧ v₀ ∈ V ∧ ∀ᶠ e in 𝓝 e₀, (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e))) (YSigma (S := T) m n Yc σ) ∧
      ∀ t : Tor (ellT T.L T.mT) → ℂ, E.IsDefinedAt Yc σ t (Φ e) → E.IsDefinedAt Yc σ t (Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e))) := by
    rw [hv₀, hV]
    exact exists_analyticAt_lieQuads (E := E) (Yc := Yc) (σ := σ) (Φ := Φ) (e₀ := e₀) (h.mono fun _ h ↦ ⟨h.lie, h.skew⟩) hU hUa hKa hψa hpa
  have hΦ₀ : Quad.move (S := T) (Φ e₀).U v₀ = Φ e₀ := by rw [hv₀, Quad.move_zero_eq]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : 𝓔 → Quad T N, Ψ = fun e ↦ Quad.move (S := T) (Φ e₀).U (v₀ + V.subtypeL (w e)) := ⟨_, rfl⟩
  have hΨ₀ : Ψ e₀ = Φ e₀ := by
    rw [hΨ]
    beta_reduce
    rw [hw₀, map_zero, add_zero, hΦ₀]
  have hΨd : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Ψ e) ∧ (Φ e).EqOn (Ψ e) (YSigma (S := T) m n Yc σ) := by
    filter_upwards [h, hwΦ] with e hde he
    rw [hΨ]
    exact ⟨he.2 (s e) hde, he.1⟩
  -- the conclusions of the proposition at the point
  have hc := E.pf Yc σ h₀.cells (Φ e₀).U (fun c ↦ s e₀ c) v₀ (memV.1 hV₀).1 (memV.1 hV₀).2
  rw [hΦ₀] at hc
  obtain ⟨-, -, -, -, -, -, ⟨-, -, hsrc, -⟩, -⟩ := hc h₀.adm fun c ↦ h₀.norm_lt c c.prop
  -- the smallness near the point
  have hrow : AnalyticAt ℂ (fun e ↦ rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) e₀ := AnalyticAt.pi fun c ↦ h𝔟a c.1 c.2
  obtain ⟨A, hA⟩ : ∃ A : 𝓔 → Form1 N (SequenceAverages.N0 T), A = fun e ↦ ((SequenceAverages.a0 T : ℝ) : ℂ) • (v₀ + V.subtypeL (w e)).1 := ⟨_, rfl⟩
  have hAc : ContinuousAt A e₀ := by
    have h₁ : ContinuousAt (fun e ↦ V.subtypeL (w e)) e₀ := ContinuousAt.comp (g := fun w : V ↦ V.subtypeL w) (f := w) (x := e₀) V.subtypeL.continuous.continuousAt hwa.continuousAt
    have h₂ : ContinuousAt (fun e ↦ (v₀ + V.subtypeL (w e)).1) e₀ := ContinuousAt.comp (g := fun q : Q4 ↦ q.1) (f := fun e ↦ v₀ + V.subtypeL (w e)) (x := e₀) continuous_fst.continuousAt (continuousAt_const.add h₁)
    rw [hA]
    exact h₂.const_smul ((SequenceAverages.a0 T : ℝ) : ℂ)
  have hΨA (e : 𝓔) : (Ψ e).U = AverageHolo.moveC (Φ e₀).U (A e) := by
    rw [hΨ, hA]
    rfl
  have hn₁ : ContinuousAt (fun e ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e))) e₀ :=
    ContinuousAt.comp (g := fun ν : retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) ν) (f := fun e ↦ rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) (x := e₀)
      (continuous_retainedTripleSetLayerNorm (Z := ZSigma E.hD m n Yc σ) (fun _ ↦ 1)).continuousAt hrow.continuousAt
  have h𝔣c : ContinuousAt (fun e ↦ (𝔣 e).val) e₀ :=
    ContinuousAt.comp (g := fun A : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ) ↦ A.val) (f := 𝔣) (x := e₀) continuous_subtype_val.continuousAt h𝔣a.continuousAt
  have hn₂ : ContinuousAt (fun e ↦ landauFieldNorm (Ψ e).U (fun _ ↦ 1) (𝔣 e).val) e₀ := by
    have h₁ : ContinuousAt (fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U q.1) (fun _ ↦ 1) q.2) (A e₀, (𝔣 e₀).val) :=
      continuousAt_landauFieldNorm (S := T) (E := Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) (V := fun q ↦ AverageHolo.moveC (Φ e₀).U q.1) (Y := fun q ↦ q.2) (q₀ := (A e₀, (𝔣 e₀).val))
        (fun μ x ↦ ContinuousAt.comp (g := fun B : Form1 N (SequenceAverages.N0 T) ↦ ((AverageHolo.moveC (Φ e₀).U B μ x : Matˣ) : Mat)) (f := fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ q.1) (x := (A e₀, (𝔣 e₀).val))
          (RelativeAverage.moveC_analyticAt (Φ e₀).U (A e₀) μ x).continuousAt continuous_fst.continuousAt) continuous_snd.continuousAt
    have h₂ : ContinuousAt (fun e ↦ (A e, (𝔣 e).val)) e₀ := hAc.prodMk h𝔣c
    have h₃ : ContinuousAt ((fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U q.1) (fun _ ↦ 1) q.2) ∘ fun e ↦ (A e, (𝔣 e).val)) e₀ :=
      ContinuousAt.comp (g := fun q : Form1 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T) ↦ landauFieldNorm (AverageHolo.moveC (Φ e₀).U q.1) (fun _ ↦ 1) q.2) (f := fun e ↦ (A e, (𝔣 e).val)) (x := e₀) h₁ h₂
    simp only [hΨA]
    exact h₃
  have hnorm : ContinuousAt (fun e ↦ Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (Ψ e).U (fun _ ↦ 1) (𝔣 e).val)) e₀ :=
    ContinuousAt.mul (f := fun _ : 𝓔 ↦ Real.exp (112 * κ)) (g := fun e ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (Ψ e).U (fun _ ↦ 1) (𝔣 e).val) continuousAt_const
      (ContinuousAt.add (f := fun e ↦ retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e))) (g := fun e ↦ landauFieldNorm (Ψ e).U (fun _ ↦ 1) (𝔣 e).val) hn₁ hn₂)
  have hlt : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀)) + landauFieldNorm (Ψ e₀).U (fun _ ↦ 1) (𝔣 e₀).val) < E.c₁₂ := by
    have h₁ := h𝔟.le
    rw [hf e₀, mul_assoc] at h₁
    rw [hΨ₀]
    linarith only [h₁, hc₁₂]
  have hle : ∀ᶠ e in 𝓝 e₀, Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e)) + landauFieldNorm (Ψ e).U (fun _ ↦ 1) (𝔣 e).val) ≤ E.c₁₂ :=
    (hnorm.eventually_lt continuousAt_const hlt).mono fun _ he ↦ he.le
  have hsm : ∀ᶠ e in 𝓝 e₀, E.IsSmallSource Yc σ (s e) (Φ e) 1 (𝔧 e) (𝔟 e) := by
    filter_upwards [hΨd, hle, hmem] with e hΨe hlee hme
    refine ⟨hme, ?_⟩
    rw [hf e, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_pos _).le) hlee
    exact landauFieldNorm_le_of_eqOn (Φ := Φ e) (Φ' := Ψ e) hΨe.2 (𝔣 e)
  refine ⟨hsm, ?_⟩
  -- the function at the move
  have hfin₁ : FiniteDimensional ℂ (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) := inferInstance
  have hfin₂ : FiniteDimensional ℂ (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) := inferInstance
  have hfin₃ : FiniteDimensional ℂ V := inferInstance
  have hfin₄ : FiniteDimensional ℂ (V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) × retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) := Module.Finite.prod
  have hfin : FiniteDimensional ℂ ((σ → ℂ) × V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) × retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) := Module.Finite.prod
  have h₁ := hsrc ((σ → ℂ) × V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) × retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) (ContinuousLinearMap.fst ℂ _ _)
    (V.subtypeL.comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))) ((ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))
    ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))) (fun w ↦ (memV.1 (V.add_mem hV₀ w.2.1.2)).1) (fun w ↦ (memV.1 (V.add_mem hV₀ w.2.1.2)).2)
    (rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀)) (𝔣 e₀) (fun c ↦ h𝔟.mem c.1 c.2) (by rw [← hΨ₀]; exact hlt.le)
  have hq : AnalyticAt ℂ (fun e ↦ ((fun c : σ ↦ s e c - s e₀ c, w e, rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e) - rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀), 𝔣 e - 𝔣 e₀) :
      (σ → ℂ) × V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) × retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))) e₀ :=
    AnalyticAt.prod (AnalyticAt.pi fun c : σ ↦ (hs c c.2).fun_sub analyticAt_const) (AnalyticAt.prod hwa (AnalyticAt.prod (hrow.fun_sub analyticAt_const) (h𝔣a.fun_sub analyticAt_const)))
  have hq₀ : ((fun c : σ ↦ s e₀ c - s e₀ c, w e₀, rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀) - rowsOf (ZSigma E.hD m n Yc σ) (𝔟 e₀), 𝔣 e₀ - 𝔣 e₀) :
      (σ → ℂ) × V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat) × retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)) = 0 := by
    rw [hw₀]
    simp only [sub_self]
    rfl
  refine (((Submodule.subtypeL (retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))).analyticAt _).comp (h₁.comp_of_eq hq hq₀)).congr ?_
  filter_upwards [h, hΨd, hsm, hle, hmem] with e hde hΨe hsme hlee hme
  have hfe : E.force Yc σ (s e) (Ψ e) (𝔧 e) = 𝔣 e := by
    rw [← hf e]
    exact (force_congr (E := E) (Yc := Yc) (σ := σ) (s := s e) (s' := s e) (Φ := Φ e) (Φ' := Ψ e) (𝔧 := 𝔧 e) (𝔧' := 𝔧 e) hde hΨe.1 hΨe.2 (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl).symm
  have hsm' : E.IsSmallSource Yc σ (s e) (Ψ e) 1 (𝔧 e) (𝔟 e) := by
    refine ⟨hme, ?_⟩
    rw [one_mul, hfe]
    exact hlee
  have h₂ : ((fun c : σ ↦ s e₀ c) + fun c : σ ↦ s e c - s e₀ c) = fun c : σ ↦ s e c := funext fun c ↦ add_sub_cancel (s e₀ c) (s e c)
  rw [sourceSolution_congr (E := E) (Yc := Yc) (σ := σ) (s := s e) (s' := s e) (Φ := Φ e) (Φ' := Ψ e) (𝔧 := 𝔧 e) (𝔧' := 𝔧 e) (𝔟 := 𝔟 e) (𝔟' := 𝔟 e) hde hΨe.1 hΨe.2 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hsme hsm' fun _ _ ↦ rfl]
  rw [sourceSolution, hfe, hΨ]
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', h₂, add_sub_cancel, Submodule.subtypeL_apply]

end ParameterFamilies

end CoreLean.WilsonLoop

end
