module

public import CoreLean.LACritQuad
public import CoreLean.LB1
public import CoreLean.ParamMonoG
public import CoreLean.RemCubeQuad
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.ParameterFamiliesShrink
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The fields with parameters along a holomorphic family

The field `𝓗°(s; 𝔟)` is holomorphic in the parameters, in the data, and in the pair (Core
`prop:parameter-field`(iii)).  Here the parameters, the data, and the frame depend on a point `e` of
a complex normed space, and the field is a holomorphic function of `e`.

## Main statements

* `ParameterFamilies.exists_analyticAt_move`: a holomorphic family of quadruples near a point is, on
  a set of sites, a holomorphic family of moves of its member at the point.
* `ParameterFamilies.analyticAt_field`, `ParameterFamilies.analyticAt_framedField`: the field along
  a family, for a fixed set of cubes.
* `DomainSeq.analyticAt_paramCubeField`: the field on the cubes of `π_n`.  The parameters may vanish
  at some points of the family, where the set of the cubes with a parameter is smaller
  (`prop:parameter-field`(iv)).

## References

* Core `def:chain-fields`, `prop:parameter-field`, `prop:chain-membership`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔]
  [NormedSpace ℂ 𝓔]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {T : SeqDom}

local notation "Q4" => Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
  Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)

/-- The quadruples of forms with values in `𝔤ᶜ` and with an antisymmetric two-form. -/
def lieQuads (hG : G.LieInput) : Submodule ℂ Q4 where
  carrier := {w | LieCQuad (S := T) G w ∧ ∀ μ ν x, w.2.1 μ ν x = -w.2.1 ν μ x}
  zero_mem' := ⟨⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    fun _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem⟩,
    fun _ _ _ ↦ neg_zero.symm⟩
  add_mem' := fun {a b} ha hb ↦ ⟨⟨fun μ x ↦ (G.lieCSubmodule hG).add_mem (ha.1.1 μ x) (hb.1.1 μ x),
    fun μ ν x ↦ (G.lieCSubmodule hG).add_mem (ha.1.2.1 μ ν x) (hb.1.2.1 μ ν x),
    fun x ↦ (G.lieCSubmodule hG).add_mem (ha.1.2.2.1 x) (hb.1.2.2.1 x),
    fun μ x ↦ (G.lieCSubmodule hG).add_mem (ha.1.2.2.2 μ x) (hb.1.2.2.2 μ x)⟩, fun μ ν x ↦ by
      change a.2.1 μ ν x + b.2.1 μ ν x = -(a.2.1 ν μ x + b.2.1 ν μ x)
      rw [ha.2 μ ν x, hb.2 μ ν x, neg_add]⟩
  smul_mem' := fun c a ha ↦ ⟨⟨fun μ x ↦ (G.lieCSubmodule hG).smul_mem c (ha.1.1 μ x),
    fun μ ν x ↦ (G.lieCSubmodule hG).smul_mem c (ha.1.2.1 μ ν x),
    fun x ↦ (G.lieCSubmodule hG).smul_mem c (ha.1.2.2.1 x),
    fun μ x ↦ (G.lieCSubmodule hG).smul_mem c (ha.1.2.2.2 μ x)⟩, fun μ ν x ↦ by
      change c • a.2.1 μ ν x = -(c • a.2.1 ν μ x)
      rw [ha.2 μ ν x, smul_neg]⟩

omit [NeZero N] in
/-- **A holomorphic family of quadruples as a family of moves**: near `e₀` the quadruples `Φ(e)` agree
on `Y` with `(e^{ia₀B(e)}U, K(e), ψ(e), p(e))`, where `U` is the configuration of `Φ(e₀)`, the
entries are holomorphic in `e` and have values in `𝔤ᶜ`, and `B(e₀) = 0`. -/
theorem exists_analyticAt_move [CompactSpace G.carrier] {Φ : 𝓔 → Quad T N} {e₀ : 𝓔}
    {Y : Set (Site (SequenceAverages.N0 T))}
    (hlie : ∀ᶠ e in 𝓝 e₀, LieCQuad (S := T) G (0, (Φ e).K, (Φ e).ψ, (Φ e).p))
    (hskew : ∀ᶠ e in 𝓝 e₀, ∀ μ ν x, (Φ e).K μ ν x = -(Φ e).K ν μ x)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → (Φ e).U μ x ∈ G.complexified)
    (hUa : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ Y → x + unit _ μ ∈ Y → x + unit _ ν ∈ Y → x + unit _ μ + unit _ ν ∈ Y →
      AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ Y, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀) :
    ∃ v : 𝓔 → Q4, AnalyticAt ℂ v e₀ ∧ v e₀ = (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) ∧
      ∀ᶠ e in 𝓝 e₀, LieCQuad (S := T) G (v e) ∧ (∀ μ ν x, (v e).2.1 μ ν x = -(v e).2.1 ν μ x) ∧
        (Φ e).EqOn (Quad.move (S := T) (Φ e₀).U (v e)) Y := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  have ha : ((SequenceAverages.a0 T : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  -- the quotient of the configurations at a bond
  obtain ⟨W, hW⟩ : ∃ W : 𝓔 → Fin 4 → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      W = fun e μ x ↦ (Φ e).U μ x * ((Φ e₀).U μ x)⁻¹ := ⟨_, rfl⟩
  have hWa (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) :
      AnalyticAt ℂ (fun e ↦ (W e μ x : Mat)) e₀ := by
    simp only [hW, Units.val_mul]
    exact (hUa μ x hx hx').fun_mul analyticAt_const
  have hW₀ (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : (W e₀ μ x : Mat) = 1 := by
    rw [hW]
    simp only [mul_inv_cancel, Units.val_one]
  have hWn : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y →
      ‖(W e μ x : Mat) - 1‖ < 1 ∧ LogM (W e μ x : Mat) ∈ G.lieC := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    by_cases hx : x ∈ Y ∧ x + unit _ μ ∈ Y
    swap
    · exact .of_forall fun _ h h' ↦ absurd ⟨h, h'⟩ hx
    have ht : Tendsto (fun e ↦ (W e μ x : Mat)) (𝓝 e₀) (𝓝 1) := by
      have h : Tendsto (fun e ↦ (W e μ x : Mat)) (𝓝 e₀) (𝓝 (W e₀ μ x : Mat)) :=
        (hWa μ x hx.1 hx.2).continuousAt
      rwa [hW₀ μ x] at h
    have h₁ : ∀ᶠ e in 𝓝 e₀, ‖(W e μ x : Mat) - 1‖ < 1 := by
      have h := (ht.sub_const (1 : Mat)).norm
      rw [sub_self, norm_zero] at h
      exact h.eventually_lt_const one_pos
    have h₂ := ht.eventually (GaugeGroup.eventually_logM_mem_lieC_of_mem_complexified G)
    filter_upwards [h₁, h₂, hU] with e he₁ he₂ he₃ _ _
    refine ⟨he₁, he₂ (W e μ x) ?_ rfl⟩
    rw [hW]
    exact G.complexified.mul_mem (he₃ μ x hx.1 hx.2)
      (G.complexified.inv_mem (hU.self_of_nhds μ x hx.1 hx.2))
  -- the entries of the family, continued by those at `e₀`
  obtain ⟨b, hb⟩ : ∃ b : 𝓔 → Form1 N (SequenceAverages.N0 T), b = fun e μ x ↦
      if x ∈ Y ∧ x + unit _ μ ∈ Y then
        (((SequenceAverages.a0 T : ℝ) : ℂ)⁻¹ * -Complex.I) • LogM (W e μ x : Mat) else 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : 𝓔 → Form2 N (SequenceAverages.N0 T), k = fun e μ ν x ↦
      if x ∈ Y ∧ x + unit _ μ ∈ Y ∧ x + unit _ ν ∈ Y ∧ x + unit _ μ + unit _ ν ∈ Y then
        (Φ e).K μ ν x else (Φ e₀).K μ ν x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : 𝓔 → Form0 N (SequenceAverages.N0 T), f = fun e x ↦
      if x ∈ Y then (Φ e).ψ x else (Φ e₀).ψ x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : 𝓔 → Form1 N (SequenceAverages.N0 T), q = fun e μ x ↦
      if x ∈ Y ∧ x + unit _ μ ∈ Y then (Φ e).p μ x else (Φ e₀).p μ x := ⟨_, rfl⟩
  have hba : AnalyticAt ℂ b e₀ := by
    refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_
    simp only [hb]
    split_ifs with h
    · refine AnalyticAt.fun_const_smul (AnalyticAt.comp_of_eq (g := LogM (N := N))
        (f := fun e ↦ (W e μ x : Mat)) (analyticOnNhd_LogM 1 ?_) (hWa μ x h.1 h.2) (hW₀ μ x))
      simp only [Set.mem_ofPred_eq, sub_self, norm_zero, zero_lt_one]
    · exact analyticAt_const
  have hka : AnalyticAt ℂ k e₀ := by
    refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun ν ↦ AnalyticAt.pi fun x ↦ ?_
    simp only [hk]
    split_ifs with h
    · exact hKa μ ν x h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact analyticAt_const
  have hfa : AnalyticAt ℂ f e₀ := by
    refine AnalyticAt.pi fun x ↦ ?_
    simp only [hf]
    split_ifs with h
    · exact hψa x h
    · exact analyticAt_const
  have hqa : AnalyticAt ℂ q e₀ := by
    refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_
    simp only [hq]
    split_ifs with h
    · exact hpa μ x h.1 h.2
    · exact analyticAt_const
  refine ⟨fun e ↦ (b e, k e, f e, q e), AnalyticAt.prod hba (AnalyticAt.prod hka (AnalyticAt.prod hfa hqa)), ?_, ?_⟩
  · have h₁ : b e₀ = 0 := by
      funext μ x
      simp only [hb, hW₀, LogM_one, smul_zero, ite_self, Pi.zero_apply]
    have h₂ : k e₀ = (Φ e₀).K := by
      funext μ ν x
      simp only [hk, ite_self]
    have h₃ : f e₀ = (Φ e₀).ψ := by
      funext x
      simp only [hf, ite_self]
    have h₄ : q e₀ = (Φ e₀).p := by
      funext μ x
      simp only [hq, ite_self]
    simp only [h₁, h₂, h₃, h₄]
  · have hl₀ := hlie.self_of_nhds
    have hs₀ := hskew.self_of_nhds
    filter_upwards [hlie, hskew, hWn] with e hl hs hw
    refine ⟨⟨fun μ x ↦ ?_, fun μ ν x ↦ ?_, fun x ↦ ?_, fun μ x ↦ ?_⟩, fun μ ν x ↦ ?_,
      fun x hx ↦ ?_, fun μ x hx hx' ↦ ⟨?_, ?_⟩, fun μ ν x h₁ h₂ h₃ h₄ ↦ ?_⟩
    · simp only [hb]
      split_ifs with h
      · exact (G.lieCSubmodule hG).smul_mem _ (hw μ x h.1 h.2).2
      · exact (G.lieCSubmodule hG).zero_mem
    · simp only [hk]
      split_ifs
      · exact hl.2.1 μ ν x
      · exact hl₀.2.1 μ ν x
    · simp only [hf]
      split_ifs
      · exact hl.2.2.1 x
      · exact hl₀.2.2.1 x
    · simp only [hq]
      split_ifs
      · exact hl.2.2.2 μ x
      · exact hl₀.2.2.2 μ x
    · simp only [hk]
      by_cases h : x ∈ Y ∧ x + unit _ μ ∈ Y ∧ x + unit _ ν ∈ Y ∧ x + unit _ μ + unit _ ν ∈ Y
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.2.1, h.2.1, add_right_comm x (unit _ μ) (unit _ ν) ▸ h.2.2.2⟩]
        exact hs μ ν x
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.2.1, h'.2.1,
          add_right_comm x (unit _ ν) (unit _ μ) ▸ h'.2.2.2⟩]
        exact hs₀ μ ν x
    · change (Φ e).ψ x = f e x
      simp only [hf]
      rw [ite_eq_left hx]
    · change (Φ e).U μ x = expU (Complex.I • (((SequenceAverages.a0 T : ℝ) : ℂ) • b e μ x)) * (Φ e₀).U μ x
      have h₁ : Complex.I • (((SequenceAverages.a0 T : ℝ) : ℂ) • b e μ x) = LogM (W e μ x : Mat) := by
        simp only [hb]
        rw [ite_eq_left ⟨hx, hx'⟩, smul_smul, smul_smul, mul_assoc, mul_inv_cancel_left₀ ha, mul_neg,
          Complex.I_mul_I, neg_neg, one_smul]
      have h₂ : expU (LogM (W e μ x : Mat)) = W e μ x := by
        refine Units.ext ?_
        rw [expU_val]
        exact exp_LogM (hw μ x hx hx').1
      rw [h₁, h₂, hW]
      exact (inv_mul_cancel_right _ _).symm
    · change (Φ e).p μ x = q e μ x
      simp only [hq]
      rw [ite_eq_left ⟨hx, hx'⟩]
    · change (Φ e).K μ ν x = k e μ ν x
      simp only [hk]
      rw [ite_eq_left ⟨h₁, h₂, h₃, h₄⟩]

variable {hG : G.LieInput} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : 𝓔 → Tor (ellT T.L T.mT) → ℂ} {Φ : 𝓔 → Quad T N}
  {𝔟 : 𝓔 → LBond T → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}

/-- **The field `𝓗°(s; 𝔟)` along a holomorphic family** (Core `prop:parameter-field`(iii), (iv)):
if near `e₀` the quadruple, the parameters, and the data are those of the proposition, and are
holomorphic at `e₀` where the field reads them, then the field is holomorphic at `e₀`. -/
theorem analyticAt_field [CompactSpace G.carrier]
    (h : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e))
    (h𝔟 : ∀ᶠ e in 𝓝 e₀, E.IsSmallData Yc σ 1 (𝔟 e))
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    AnalyticAt ℂ (fun e ↦ E.field Yc σ (s e) (Φ e) (𝔟 e)) e₀ := by
  have h₀ := h.self_of_nhds
  have h𝔟₀ := h𝔟.self_of_nhds
  obtain ⟨v, hva, hv₀, hv⟩ := exists_analyticAt_move (G := G) (Φ := Φ) (e₀ := e₀)
    (Y := YSigma (S := T) m n Yc σ) (h.mono fun _ h ↦ h.lie) (h.mono fun _ h ↦ h.skew) hU hUa hKa hψa hpa
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ Q4, V = lieQuads (T := T) hG := ⟨_, rfl⟩
  have memV {w : Q4} : w ∈ V ↔ LieCQuad (S := T) G w ∧ ∀ μ ν x, w.2.1 μ ν x = -w.2.1 ν μ x := by
    rw [hV]
    exact Iff.rfl
  have hV₀ : ((0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) : Q4) ∈ V := memV.2 ⟨h₀.lie, h₀.skew⟩
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  obtain ⟨w, hw⟩ : ∃ w : 𝓔 → V, w = fun e ↦ LinearMap.toContinuousLinearMap π (v e - v e₀) := ⟨_, rfl⟩
  have hwa : AnalyticAt ℂ w e₀ := by
    rw [hw]
    exact ((LinearMap.toContinuousLinearMap π).analyticAt _).comp (hva.fun_sub analyticAt_const)
  have hw₀ : w e₀ = 0 := by
    rw [hw]
    simp only [sub_self, map_zero]
  have hadm : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) (N := N) G E.ccube E.cE E.RX E.γ E.β)
      (YSigma (S := T) m n Yc σ) (Quad.move (S := T) (Φ e₀).U (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p)) := by
    rw [Quad.move_zero_eq]
    exact h₀.adm
  -- the function with parameters, for data which are holomorphic
  have key (𝔡 : 𝓔 → LBond T → Mat) (h𝔡 : ∀ᶠ e in 𝓝 e₀, E.IsSmallData Yc σ 1 (𝔡 e))
      (h𝔡a : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔡 e c) e₀) :
      AnalyticAt ℂ (fun e ↦ (E.solution Yc σ (s e) (Φ e) (𝔡 e)).val) e₀ := by
    have h1 := paramField_quad_analyticAt hG (E.pf Yc) σ h₀.cells (Φ e₀).U
      (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) h₀.lie h₀.skew hadm (W := V) V.subtypeL
      (fun w ↦ (memV.1 (V.add_mem hV₀ w.2)).1) (fun w ↦ (memV.1 (V.add_mem hV₀ w.2)).2) (fun c ↦ s e₀ c)
      (fun c ↦ h₀.norm_lt c c.2) (rowsOf (ZSigma E.hD m n Yc σ) (𝔡 e₀))
      (fun c ↦ h𝔡.self_of_nhds.mem c.1 c.2) (by
        have h2 := h𝔡.self_of_nhds.le
        rwa [one_mul] at h2)
    have h2 : AnalyticAt ℂ (fun e ↦ ((fun c : σ ↦ s e c, w e, rowsOf (ZSigma E.hD m n Yc σ) (𝔡 e)) :
        (σ → ℂ) × V × (retainedTripleSetRows (ZSigma E.hD m n Yc σ) → Mat))) e₀ :=
      AnalyticAt.prod (AnalyticAt.pi fun c : σ ↦ hs c c.2) (AnalyticAt.prod hwa (AnalyticAt.pi fun c ↦ h𝔡a c.1 c.2))
    refine (AnalyticAt.comp_of_eq h1 h2 (by rw [hw₀])).congr ?_
    filter_upwards [hv, h, h𝔡] with e he hde h𝔡e
    have h3 : (0, (Φ e₀).K, (Φ e₀).ψ, (Φ e₀).p) + V.subtypeL (w e) = v e := by
      have h4 : v e - v e₀ ∈ V := by
        rw [hv₀]
        exact V.sub_mem (memV.2 ⟨he.1, he.2.1⟩) hV₀
      have h5 : w e = ⟨v e - v e₀, h4⟩ := by
        rw [hw]
        exact LinearMap.congr_fun hπ ⟨v e - v e₀, h4⟩
      rw [h5, ← hv₀]
      exact add_sub_cancel (v e₀) (v e)
    have h4 : E.IsDefinedAt Yc σ (s e) (Quad.move (S := T) (Φ e₀).U (v e)) :=
      { cells := hde.cells
        norm_lt := hde.norm_lt
        lie := ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, he.1.2.1, he.1.2.2.1, he.1.2.2.2⟩
        skew := he.2.1
        adm := admissible_QXT_eqOn G E.ccube E.cE E.RX E.γ E.β hde.adm he.2.2.symm }
    rw [solution_congr hde h4 he.2.2 (fun _ _ ↦ rfl) h𝔡e h𝔡e fun _ _ ↦ rfl]
    simp only [Function.comp_apply]
    rw [h3]
    rfl
  have k₁ : AnalyticAt ℂ (fun e ↦ (E.solution Yc σ (s e) (Φ e) (𝔟 e)).val) e₀ :=
    key 𝔟 h𝔟 fun c hc ↦ h𝔟a c hc
  have hz : ∀ᶠ e in 𝓝 e₀, E.IsSmallData Yc σ 1 (0 : LBond T → Mat) :=
    h𝔟.mono fun e (h : E.IsSmallData Yc σ 1 (𝔟 e)) ↦ IsSmallData.zero (E := E) (𝔟 := 𝔟 e) zero_le_one h
  have hza : AnalyticAt ℂ (fun _ : 𝓔 ↦ (0 : Mat)) e₀ := analyticAt_const
  have k₂ : AnalyticAt ℂ (fun e ↦ (E.solution Yc σ (s e) (Φ e) (0 : LBond T → Mat)).val) e₀ :=
    key (fun _ ↦ (0 : LBond T → Mat)) hz fun _ _ ↦ hza
  simp only [field]
  exact AnalyticAt.fun_sub k₁ k₂

/-! ### The hypotheses near a point -/

/-- **The quadruples of a holomorphic family are those of the proposition near a point**, if the one
at the point is admissible for the smaller domains (Core, `def:walk-expansion`: the sets `𝔔` are
open). -/
theorem eventually_isDefinedAt [CompactSpace G.carrier]
    (h₀ : E.shrink.IsDefinedAt Yc σ (s e₀) (Φ e₀))
    (hlie : ∀ᶠ e in 𝓝 e₀, LieCQuad (S := T) G (0, (Φ e).K, (Φ e).ψ, (Φ e).p))
    (hskew : ∀ᶠ e in 𝓝 e₀, ∀ μ ν x, (Φ e).K μ ν x = -(Φ e).K ν μ x)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀) :
    ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e) := by
  obtain ⟨v, hva, hv₀, hv⟩ := exists_analyticAt_move (G := G) (Φ := Φ) (e₀ := e₀)
    (Y := YSigma (S := T) m n Yc σ) hlie hskew hU hUa hKa hψa hpa
  have hloc : IsLocalDomains G (QXT (hM := E.hM) (hR := E.hR) (N := N) G E.shrink.ccube E.shrink.cE E.RX E.γ E.β) :=
    qXT_localDomains hG ((min_le_right _ _).trans (min_le_right _ _)) (min_le_right _ _) (min_le_right _ _) E.RX E.γ E.β
  have h₁ : ∀ᶠ e in 𝓝 e₀, ∀ q : WalkFamilies.Cube T E.hM E.hR, ∀ r ∈ Finset.range (E.RW + 1),
      (toDomainsDirichlet T E.hM E.hR E.hD).InD q → enl q (r + 9) ⊆ YSigma (S := T) m n Yc σ →
      LieCQuad (S := T) G (v e) → Quad.move (S := T) (Φ e₀).U (v e) ∈
        QXT (hM := E.hM) (hR := E.hR) (N := N) G E.shrink.ccube E.shrink.cE E.RX E.γ E.β q r := by
    refine eventually_all.2 fun q ↦ (eventually_all_finset _).2 fun r hr ↦ ?_
    by_cases hq : (toDomainsDirichlet T E.hM E.hR E.hD).InD q ∧ enl q (r + 9) ⊆ YSigma (S := T) m n Yc σ
    swap
    · exact .of_forall fun _ h h' ↦ absurd ⟨h, h'⟩ hq
    have h1 := hloc.2 q r (Φ e₀).U (v e₀) hv.self_of_nhds.1 (by
      rw [hv₀, Quad.move_zero_eq]
      exact h₀.adm q r hq.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) hq.2)
    exact (hva.continuousAt.eventually h1).mono fun _ h _ _ ↦ h
  have h₂ : ∀ᶠ e in 𝓝 e₀, ∀ c ∈ σ, ‖s e c‖ < Real.exp κ := (eventually_all_finset _).2 fun c hc ↦
    (hs c hc).continuousAt.norm.eventually_lt_const (h₀.norm_lt c hc)
  filter_upwards [hlie, hskew, hv, h₁, h₂] with e hl hk he h₁ h₂
  have hadm : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) (N := N) G E.shrink.ccube E.shrink.cE E.RX E.γ E.β)
      (YSigma (S := T) m n Yc σ) (Quad.move (S := T) (Φ e₀).U (v e)) :=
    fun q r hq hr hY ↦ h₁ q r (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) hq hY he.1
  exact {
    cells := h₀.cells
    norm_lt := h₂
    lie := hl
    skew := hk
    adm := admissible_QXT_eqOn G E.ccube E.cE E.RX E.γ E.β
      (admissible_mono_dom (min_le_left _ _) (min_le_left _ _) hadm) he.2.2 }

/-- **Data of half the allowed size stay small near a point.** -/
theorem eventually_isSmallData (hc : 0 < E.c₁₂) (h₀ : E.IsSmallData Yc σ 2 (𝔟 e₀))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 e c ∈ G.lieC)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    ∀ᶠ e in 𝓝 e₀, E.IsSmallData Yc σ 1 (𝔟 e) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = E.c₁₂ / Real.exp (112 * κ) := ⟨_, rfl⟩
  have hexp : 0 < Real.exp (112 * κ) := Real.exp_pos _
  have hM₀ : 0 < M := hM ▸ div_pos hc hexp
  have hle : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ (𝔟 e₀)) < M := by
    rw [hM, lt_div_iff₀ hexp]
    have h1 := h₀.le
    linarith only [h1, hc]
  have h₁ : ∀ᶠ e in 𝓝 e₀, ∀ c : retainedTripleSetRows (ZSigma E.hD m n Yc σ),
      retainedAverageLayerWeight T (fun _ ↦ 1) (-1) c.val * ‖𝔟 e c.val‖ < M := by
    refine eventually_all.2 fun c ↦ ?_
    have h2 : retainedAverageLayerWeight T (fun _ ↦ 1) (-1) c.val * ‖𝔟 e₀ c.val‖ ≤
        retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ (𝔟 e₀)) := by
      refine le_csSup (Set.Finite.bddAbove ((Set.finite_range fun c :
        retainedTripleSetRows (ZSigma E.hD m n Yc σ) ↦
          retainedAverageLayerWeight T (fun _ ↦ 1) (-1) c.val * ‖𝔟 e₀ c.val‖).subset ?_)) ⟨c, rfl⟩
      rintro _ ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    exact (continuousAt_const.mul (h𝔟a c.1 c.2).continuousAt.norm).eventually_lt_const (h2.trans_lt hle)
  filter_upwards [hmem, h₁] with e he h₁
  refine ⟨he, ?_⟩
  have h2 : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ (𝔟 e)) ≤ M := by
    refine Real.sSup_le ?_ hM₀.le
    rintro _ ⟨c, rfl⟩
    exact (h₁ c).le
  calc 1 * Real.exp (112 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ (𝔟 e))
      ≤ 1 * Real.exp (112 * κ) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = E.c₁₂ := by rw [one_mul, hM, mul_div_cancel₀ _ hexp.ne']

/-- **The field in a frame along a holomorphic family** (Core `def:chain-fields`,
`prop:parameter-field`(iii), (iv)): the statement of `analyticAt_field` for the field formed in the
frame of a gauge transformation which is holomorphic on `Y(σ)`. -/
theorem analyticAt_framedField [CompactSpace G.carrier]
    {k : 𝓔 → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e))
    (h𝔟 : ∀ᶠ e in 𝓝 e₀, E.IsSmallData Yc σ 1 (gaugeRow (k e)⁻¹ (𝔟 e)))
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Mat)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (hka : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (k e x : Mat)) e₀)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    AnalyticAt ℂ (fun e ↦ E.framedField Yc σ (s e) (Φ e) (k e) (𝔟 e)) e₀ := by
  have H : AnalyticAt ℂ (fun e ↦ E.field Yc σ (s e) (Φ e) (gaugeRow (k e)⁻¹ (𝔟 e))) e₀ := by
    refine analyticAt_field (𝔟 := fun e ↦ gaugeRow (k e)⁻¹ (𝔟 e)) h h𝔟 hU hs hUa hKa hψa hpa fun c hc ↦ ?_
    have hr : c.1.2.1 ∈ region T m n Yc σ := zSigma_subset_region hc
    have hx : BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ := by
      change T.ef (BlockFormDirichlet.LayerBump.initialFine T c) ∈ region T m n Yc σ
      rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
    exact analyticAt_Ad_inv (k := fun e ↦ k e (BlockFormDirichlet.LayerBump.initialFine T c))
      (X := fun e ↦ 𝔟 e c) (hka _ hx) (h𝔟a c hr)
  refine AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_
  have hx₁ : AnalyticAt ℂ (fun e ↦ E.field Yc σ (s e) (Φ e) (gaugeRow (k e)⁻¹ (𝔟 e)) μ x) e₀ :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 H μ) x
  by_cases hx : x ∈ YSigma (S := T) m n Yc σ
  · have hk : AnalyticAt ℂ (fun e ↦ (k e x : Mat)) e₀ := hka x hx
    exact (hk.fun_mul hx₁).fun_mul hk.val_units_inv
  · refine (analyticAt_const (v := (0 : Mat))).congr (.of_forall fun e ↦ ?_)
    change (0 : Mat) = Ad (k e x) (E.field Yc σ (s e) (Φ e) (gaugeRow (k e)⁻¹ (𝔟 e)) μ x)
    rw [field_apply_eq_zero hx μ, Ad, mul_zero, zero_mul]

/-- **The field does not depend on the cubes on which the parameters vanish** (Core
`prop:parameter-field`(iv), the last sentence). -/
theorem field_eq_field_of_subset {t : Tor (ellT T.L T.mT) → ℂ} {Ψ : Quad T N}
    {𝔡 : LBond T → Matrix (Fin N) (Fin N) ℂ} {σ' : Finset (Tor (ellT T.L T.mT))}
    (h : E.IsDefinedAt Yc σ t Ψ) (hσ : σ' ⊆ σ) (ht : ∀ c ∈ σ, c ∉ σ' → t c = 0)
    (h𝔡 : E.IsSmallData Yc σ 1 𝔡) : E.field Yc σ t Ψ 𝔡 = E.field Yc σ' t Ψ 𝔡 := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K : Finset σ, finT K = σ' := by
    refine ⟨Finset.univ.filter fun c ↦ c.1 ∈ σ', Finset.ext fun c ↦ ?_⟩
    constructor
    · intro hc
      have h1 := (mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, finT_sub _ hc⟩).1 hc
      exact (Finset.mem_filter.1 h1).2
    · intro hc
      exact (mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, hσ hc⟩).2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have hadm := h.adm
  rw [← Quad.move_zero_eq Ψ] at hadm
  have key {𝔡 : LBond T → Matrix (Fin N) (Fin N) ℂ} (h𝔡 : E.IsSmallData Yc σ 1 𝔡) :
      (E.solution Yc σ t Ψ 𝔡).val = (E.solution Yc (finT K) t Ψ 𝔡).val := by
    have hle : Real.exp (112 * κ) * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (rowsOf _ 𝔡) ≤ E.c₁₂ := by
      have h1 := h𝔡.le
      rwa [one_mul] at h1
    -- the data cut to `Z(σ)`
    obtain ⟨𝔡₀, h𝔡₀⟩ : ∃ 𝔡₀ : LBond T → Matrix (Fin N) (Fin N) ℂ,
        𝔡₀ = fun c ↦ if c.1.2.1 ∈ ZSigma E.hD m n Yc σ then 𝔡 c else 0 := ⟨_, rfl⟩
    have hrows {Z : Set (Tor (ellT T.L T.mT))} (hZ : Z ⊆ ZSigma E.hD m n Yc σ) :
        rowsOf Z 𝔡₀ = rowsOf Z 𝔡 := by
      rw [h𝔡₀]
      exact funext fun c ↦ ite_eq_left (hZ c.prop)
    have h₂ := E.mono Yc σ h.cells Ψ.U _ h.lie h.skew hadm 𝔡₀ (fun c ↦ ?_) (fun σ' hσ' ↦ ?_) K
      (fun c ↦ t c) (fun c ↦ h.norm_lt c c.prop)
      fun c hc ↦ ht c c.prop fun hc' ↦ hc ((mem_finT K c).1 hc')
    · rw [hrows subset_rfl, hrows (ZSigma_mono (Finset.coe_subset.2 (finT_sub K))),
        Quad.move_zero_eq] at h₂
      exact h₂
    · rw [h𝔡₀]
      change (if c.1.2.1 ∈ ZSigma E.hD m n Yc σ then 𝔡 c else 0) ∈ G.lieC
      split_ifs with hc
      · exact h𝔡.mem c hc
      · exact (G.lieCSubmodule hG).zero_mem
    · have hZ := ZSigma_mono (hD := E.hD) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 hσ')
      rw [hrows hZ]
      exact (mul_le_mul_of_nonneg_left (layerNorm_rowRes_le hZ (rowsOf _ 𝔡)) (Real.exp_pos _).le).trans
        hle
  rw [field, field, key h𝔡, key (h𝔡.zero zero_le_one)]

end ParameterFamilies

/-! ### The field on the cubes -/

namespace DomainSeq

variable {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R}
  {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {A₀ B : Finset (C.pi n hn).Idx} {s : 𝓔 → (C.pi n hn).Idx → ℂ} {F : 𝓔 → PairFrame N C.size}
  {𝔟 : 𝓔 → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}

/-- **The field is defined near a point of a holomorphic family** (Core, `def:walk-expansion`: the sets `𝔔` are open), for all parameters which live on the cubes of `B`, if at the point the frame is one of the proposition for the smaller local domains. -/
theorem eventually_isCubeFieldDefined [CompactSpace G.carrier]
    (hdef : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' →
      D.IsCubeFieldDefined E.shrink A₀ s' (F e₀) B)
    (hlie : ∀ᶠ e in 𝓝 e₀, (∀ μ ν x, (F e).K μ ν x ∈ G.lieC ∧ (F e).K μ ν x = -(F e).K ν μ x) ∧
      (∀ x, (F e).ψ x ∈ G.lieC) ∧ ∀ μ x, (F e).p μ x ∈ G.lieC)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → (F e).config μ x ∈ G.complexified)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀) :
    ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsCubeFieldDefined E A₀ s' (F e) B := by
  classical
  -- parameters which do not vanish on the cubes of `B`
  obtain ⟨t, ht⟩ : ∃ t : (C.pi n hn).Idx → ℂ, t = fun i ↦ if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0 :=
    ⟨_, rfl⟩
  have hexp : 0 < Real.exp κ := Real.exp_pos κ
  have htB : CubeSystem.IsCubeParameters κ A₀ B t := by
    refine ⟨fun i hi _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [ht]
      exact ite_eq_right hi
    · rw [ht]
      change ‖(if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0)‖ < Real.exp κ
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hexp).le]
        exact half_lt_self hexp
      · rwa [norm_zero]
  have hmem {i : (C.pi n hn).Idx} (hi : i ∈ B) (hi₀ : i ∉ A₀) : i ∈ CubeSystem.parameterCubes A₀ t := by
    refine CubeSystem.mem_parameterCubes.2 ⟨hi₀, ?_⟩
    rw [ht]
    change (if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0) ≠ 0
    rw [ite_eq_left hi]
    exact Complex.ofReal_ne_zero.2 (half_pos hexp).ne'
  have hX : CubeSystem.fieldCubes A₀ t ⊆ A₀ ∪ B := htB.fieldCubes_subset
  have hY {y : Site (SequenceAverages.N0 D.toSeqDom)}
      (hy : y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      y.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    rw [ySigma_torusRegion] at hy
    exact CubeGrid.unionSites_mono hX hy
  have hY' {y : Site (SequenceAverages.N0 D.toSeqDom)} {ν : Fin 4}
      (hy : y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      y.cast D.size_eq_N0.symm + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    have h1 := hY hy
    rwa [Site.cast_add_unit] at h1
  -- the hypotheses for the cubes of `B` near the point
  have hWc' : ∀ᶠ e in 𝓝 e₀, ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      ((F e).toQuad D).U ν y ∈ G.complexified := by
    filter_upwards [hWc] with e he ν y hy _
    change (F e).config.cast D.size_eq_N0 ν y ∈ G.complexified
    rw [Config.cast_apply_eq]
    exact he ν _ (hY hy)
  have hUa' : ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ (((F e).toQuad D).U ν y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    intro ν y hy hy'
    refine (hWa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = ((F e).config.cast D.size_eq_N0 ν y : Matrix (Fin N) (Fin N) ℂ)
    rw [Config.cast_apply_eq]
  have hKa' : ∀ ν ρ y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      y + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      y + unit _ ν + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).K ν ρ y) e₀ := by
    intro ν ρ y h₁ h₂ h₃ h₄
    refine hKa ν ρ _ (hY h₁) (hY' h₂) (hY' h₃) ?_
    have h5 := hY' h₄
    rwa [Site.cast_add_unit] at h5
  have hpa' : ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).p ν y) e₀ := by
    intro ν y hy hy'
    refine (hpa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = Form1.cast D.size_eq_N0 (F e).p ν y
    rw [Form1.cast_apply_eq]
  have hd : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t))
      (D.torusParameters t) ((F e).toQuad D) := by
    have h1 := (hdef t htB).isDefinedAt
    refine ParameterFamilies.eventually_isDefinedAt (Φ := fun e ↦ (F e).toQuad D)
      (s := fun _ ↦ D.torusParameters t) h1
      (hlie.mono fun e he ↦ ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ _ _ ↦ (he.1 _ _ _).1,
        fun _ ↦ he.2.1 _, fun ν y ↦ ?_⟩) (hlie.mono fun e he _ _ _ ↦ (he.1 _ _ _).2) hWc'
      (fun _ _ ↦ analyticAt_const) hUa' hKa' (fun y hy ↦ hψa _ (hY hy)) hpa'
    change Form1.cast D.size_eq_N0 (F e).p ν y ∈ G.lieC
    rw [Form1.cast_apply_eq]
    exact he.2.2 _ _
  filter_upwards [hlie, hd] with e he hd s' hs'
  have hadm := hd.adm
  rw [ySigma_torusRegion] at hadm
  refine ⟨hs', fun _ _ _ ↦ (he.1 _ _ _).1, he.2.1, he.2.2, fun _ _ _ ↦ (he.1 _ _ _).2, hadm.mono fun y hy ↦ ?_⟩
  refine CubeGrid.unionSites_mono (fun i hi ↦ ?_) hy
  rcases Finset.mem_union.1 hi with hi | hi
  · exact Finset.mem_union_left _ hi
  · obtain ⟨hi₀, hi₁⟩ := CubeSystem.mem_parameterCubes.1 hi
    exact Finset.mem_union_right _ (hmem (by_contra fun hiB ↦ hi₁ (hs'.eq_zero i hiB hi₀)) hi₀)

/-- **The field on the cubes along a holomorphic family**, if it is defined with small data at all points near `e₀` (Core `def:chain-fields`, `prop:parameter-field`(iii), (iv)). -/
theorem analyticAt_paramCubeField_of_eventually [CompactSpace G.carrier]
    (hs : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters κ A₀ B (s e))
    (hsa : ∀ i ∈ B, AnalyticAt ℂ (fun e ↦ s e i) e₀)
    (hdef : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' →
      D.IsCubeFieldDefined E A₀ s' (F e) B)
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' →
      ∀ᶠ e in 𝓝 e₀, D.IsSmallCubeData E A₀ s' (F e) 1 (𝔟 e))
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → (F e).config μ x ∈ G.complexified)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B),
      AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun e ↦ D.paramCubeField E A₀ (s e) (F e) (𝔟 e) μ x) e₀ := by
  classical
  -- parameters which do not vanish on the cubes of `B`
  obtain ⟨t, ht⟩ : ∃ t : (C.pi n hn).Idx → ℂ, t = fun i ↦ if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0 :=
    ⟨_, rfl⟩
  have hexp : 0 < Real.exp κ := Real.exp_pos κ
  have htB : CubeSystem.IsCubeParameters κ A₀ B t := by
    refine ⟨fun i hi _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [ht]
      exact ite_eq_right hi
    · rw [ht]
      change ‖(if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0)‖ < Real.exp κ
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hexp).le]
        exact half_lt_self hexp
      · rwa [norm_zero]
  have hmem {i : (C.pi n hn).Idx} (hi : i ∈ B) (hi₀ : i ∉ A₀) : i ∈ CubeSystem.parameterCubes A₀ t := by
    refine CubeSystem.mem_parameterCubes.2 ⟨hi₀, ?_⟩
    rw [ht]
    change (if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0) ≠ 0
    rw [ite_eq_left hi]
    exact Complex.ofReal_ne_zero.2 (half_pos hexp).ne'
  have htor (q : (C.pi n hn).Idx → ℂ) (i : (C.pi n hn).Idx) :
      D.torusParameters q (C.emb ((C.pi n hn).centre i)) = q i :=
    congrArg q (Scales.gridIndex_emb_centre (S := C.toScales)
      (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) i)
  have hX : CubeSystem.fieldCubes A₀ t ⊆ A₀ ∪ B := htB.fieldCubes_subset
  have hY {y : Site (SequenceAverages.N0 D.toSeqDom)}
      (hy : y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      y.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    rw [ySigma_torusRegion] at hy
    exact CubeGrid.unionSites_mono hX hy
  have hY' {y : Site (SequenceAverages.N0 D.toSeqDom)} {ν : Fin 4}
      (hy : y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      y.cast D.size_eq_N0.symm + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    have h1 := hY hy
    rwa [Site.cast_add_unit] at h1
  -- the hypotheses for the cubes of `B` near the point
  have hWc' : ∀ᶠ e in 𝓝 e₀, ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      ((F e).toQuad D).U ν y ∈ G.complexified := by
    filter_upwards [hWc] with e he ν y hy _
    change (F e).config.cast D.size_eq_N0 ν y ∈ G.complexified
    rw [Config.cast_apply_eq]
    exact he ν _ (hY hy)
  have hsa' : ∀ c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ t),
      AnalyticAt ℂ (fun e ↦ D.torusParameters (s e) c) e₀ := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    have hiB : i ∈ B := by
      by_contra hiB
      exact (CubeSystem.mem_parameterCubes.1 hi).2 (htB.eq_zero i hiB (CubeSystem.mem_parameterCubes.1 hi).1)
    exact (hsa i hiB).congr (.of_forall fun e ↦ (htor (s e) i).symm)
  have hUa' : ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ (((F e).toQuad D).U ν y : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
    intro ν y hy hy'
    refine (hWa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = ((F e).config.cast D.size_eq_N0 ν y : Matrix (Fin N) (Fin N) ℂ)
    rw [Config.cast_apply_eq]
  have hKa' : ∀ ν ρ y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      y + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      y + unit _ ν + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).K ν ρ y) e₀ := by
    intro ν ρ y h₁ h₂ h₃ h₄
    refine hKa ν ρ _ (hY h₁) (hY' h₂) (hY' h₃) ?_
    have h5 := hY' h₄
    rwa [Site.cast_add_unit] at h5
  have hpa' : ∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n
        (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) →
      AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).p ν y) e₀ := by
    intro ν y hy hy'
    refine (hpa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = Form1.cast D.size_eq_N0 (F e).p ν y
    rw [Form1.cast_apply_eq]
  have hd : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t))
      (D.torusParameters (s e)) ((F e).toQuad D) := by
    filter_upwards [hdef, hs] with e h1 hse
    have h2 := (h1 t htB).isDefinedAt
    exact ⟨h2.cells, fun c hc ↦ hse.norm_lt _ (gridIndex_notMem_of_mem_torusCubes hc), h2.lie, h2.skew, h2.adm⟩
  have hcm {c : LBond D.toSeqDom} (hc : c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) :=
    CubeGrid.unionSites_mono hX (centre_mem_of_mem_region hc)
  have hb := h𝔟 t htB
  have H : AnalyticAt ℂ (fun e ↦ E.framedField (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t)) (D.torusParameters (s e)) ((F e).toQuad D)
      ((F e).toGauge D) (𝔟 e)) e₀ := by
    exact ParameterFamilies.analyticAt_framedField (Φ := fun e ↦ (F e).toQuad D)
      (k := fun e ↦ (F e).toGauge D) (s := fun e ↦ D.torusParameters (s e)) hd hb hWc' hsa' hUa' hKa'
      (fun y hy ↦ hψa _ (hY hy)) hpa' (fun y hy ↦ hka _ (hY hy)) fun c hc ↦ h𝔟a c (hcm hc)
  have H₁ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 H μ) (x.cast D.size_eq_N0)
  refine H₁.congr ?_
  filter_upwards [hs, hd, hb] with e hse hd hb
  have h2 : E.field (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t))
      (D.torusParameters (s e)) ((F e).toQuad D) (ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) =
      E.field (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ (s e)))
        (D.torusParameters (s e)) ((F e).toQuad D)
        (ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) := by
    refine ParameterFamilies.field_eq_field_of_subset hd
      (Finset.image_subset_image fun i hi ↦ ?_) (fun c hc hc' ↦ ?_) hb
    · obtain ⟨hi₀, hi⟩ := CubeSystem.mem_parameterCubes.1 hi
      exact hmem (by_contra fun hiB ↦ hi (hse.eq_zero i hiB hi₀)) hi₀
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      rw [htor (s e) i]
      by_contra h3
      exact hc' (Finset.mem_image_of_mem _ (CubeSystem.mem_parameterCubes.2
        ⟨(CubeSystem.mem_parameterCubes.1 hi).1, h3⟩))
  rw [paramCubeField, Form1.cast_apply_eq, ParameterFamilies.framedField, ParameterFamilies.framedField, h2]

/-- **The field on the cubes along a holomorphic family** (Core `def:chain-fields`,
`prop:parameter-field`(iii), (iv)): let the parameters live on the cubes of `B`, and let the frame and
the data at `e₀` be those of the proposition for all parameters of this kind, the frame for the
smaller local domains and the data with half the size.  If the parameters are holomorphic at `e₀`, and
the frame and the data are so in the cubes of `B` and of the centre, then the field is holomorphic at
`e₀`. -/
theorem analyticAt_paramCubeField [CompactSpace G.carrier]
    (hs : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters κ A₀ B (s e))
    (hsa : ∀ i ∈ B, AnalyticAt ℂ (fun e ↦ s e i) e₀)
    (hc : 0 < E.c₁₂)
    (hdef : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' →
      D.IsCubeFieldDefined E.shrink A₀ s' (F e₀) B)
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' →
      D.IsSmallCubeData E A₀ s' (F e₀) 2 (𝔟 e₀))
    (hlie : ∀ᶠ e in 𝓝 e₀, (∀ μ ν x, (F e).K μ ν x ∈ G.lieC ∧ (F e).K μ ν x = -(F e).K ν μ x) ∧
      (∀ x, (F e).ψ x ∈ G.lieC) ∧ ∀ μ x, (F e).p μ x ∈ G.lieC)
    (h𝔟c : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (A₀ ∪ B) → ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e) c ∈ G.lieC)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → (F e).config μ x ∈ G.complexified)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) →
      AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B),
      AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) (μ : Fin 4) (x : Site C.size) :
    AnalyticAt ℂ (fun e ↦ D.paramCubeField E A₀ (s e) (F e) (𝔟 e) μ x) e₀ := by
  refine analyticAt_paramCubeField_of_eventually hs hsa (eventually_isCubeFieldDefined hdef hlie hWc hWa hKa hψa hpa)
    (fun t htB ↦ ?_) hWc hWa hKa hψa hpa hka h𝔟a μ x
  have hX : CubeSystem.fieldCubes A₀ t ⊆ A₀ ∪ B := htB.fieldCubes_subset
  have hY {y : Site (SequenceAverages.N0 D.toSeqDom)}
      (hy : y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      y.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    rw [ySigma_torusRegion] at hy
    exact CubeGrid.unionSites_mono hX hy
  have hcm {c : LBond D.toSeqDom} (hc : c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ t))) :
      (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) :=
    CubeGrid.unionSites_mono hX (centre_mem_of_mem_region hc)
  refine ParameterFamilies.eventually_isSmallData
    (𝔟 := fun e ↦ ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) hc (h𝔟 t htB)
    (h𝔟c.mono fun e he c hc ↦ he c (hcm (ParameterFamilies.zSigma_subset_region hc))) fun c hc ↦ ?_
  have hr := ParameterFamilies.zSigma_subset_region hc
  have hx : BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c ∈ YSigma (S := D.toSeqDom) C.eM n
      (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ t)) := by
    change D.toSeqDom.ef (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) ∈
      ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
        (D.torusCubes (CubeSystem.parameterCubes A₀ t))
    rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
  exact analyticAt_Ad_inv
    (k := fun e ↦ (F e).toGauge D (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c))
    (X := fun e ↦ 𝔟 e c) (hka _ (hY hx)) (h𝔟a c (hcm hr))

end DomainSeq

end CoreLean.WilsonLoop

end
