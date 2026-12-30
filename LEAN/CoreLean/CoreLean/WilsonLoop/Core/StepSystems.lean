module

public import CoreLean.WilsonLoop.Core.StepArgAdmissible
public import CoreLean.WilsonLoop.Core.OuterFieldPair

@[expose] public section

/-!
# The systems near a representative

Core, the proof of `thm:step-density` ("The domains and part (iii)"): the arguments of a part of a boundary term are those which lie in a system of holomorphic data.
A representative lies in a system if the conditions of the system hold at all parameters near its own.

* `RepArgs.coords`: the parameters of a representative over itself.
* `RepArgs.Represents.mem_sysDat`: conditions which hold near the parameters of a representative, and which make an open set a system, put the arguments in the set
  of the part.
* `RepArgs.eventually_vector`, `RepArgs.eventually_formBound`, `RepArgs.eventually_localSize`, `IsStepArg.eventually`: the bounds of a step's argument hold near a representative with numbers which are larger by an arbitrary `ε > 0`.
* `exists_eventually_admissible`: the quadruples `q_s`, `|s| ≤ B`, of the arguments near a representative are admissible, if the bounds of a step's argument hold
  at the representative.
* `RepArgs.SmallAt.eventually`: the bounds of the outer fields are strict, and hold near a representative.
-/

open Set Filter

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity RetainedGauge RetainedUnit RetainedSmallField WalkFamilies LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section General

variable {n j : ℕ} [NeZero n] {P : Type*} {Y W : Finset (Site n)}

variable (hG) in
/-- **The parameters of a representative over itself**: its forms and its boundary field, and the logarithm `0` of the change of the rotation. -/
def RepArgs.coords (x : RepArgs N n j) : RepCoords hG n j :=
  (fun μ y => WalkFamilies.projC hG (x.A μ y), fun μ y => WalkFamilies.projC hG (x.p μ y), 0, fun i μ y => WalkFamilies.projC hG (x.h i μ y))

omit [NeZero n] in
theorem RepArgs.ofCoords_coords {x : RepArgs N n j} (hA : ∀ μ y, x.A μ y ∈ G.lieC) (hp : ∀ μ y, x.p μ y ∈ G.lieC) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) :
    x.ofCoords (x.coords hG) = x := by
  have e1 : (fun μ y => ((WalkFamilies.projC hG (x.A μ y) : G.lieCSubmodule hG) : Mat)) = x.A := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hA μ y)
  have e2 : (fun μ y => ((WalkFamilies.projC hG (x.p μ y) : G.lieCSubmodule hG) : Mat)) = x.p := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hp μ y)
  have e3 : (fun i μ y => ((WalkFamilies.projC hG (x.h i μ y) : G.lieCSubmodule hG) : Mat)) = x.h :=
    funext fun i => funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hh i μ y)
  have e4 : (fun y => expU (((0 : Site n → G.lieCSubmodule hG) y : G.lieCSubmodule hG) : Mat) * x.r y) = x.r := funext fun y => by
    show expU (0 : Mat) * x.r y = x.r y
    rw [expU_zero, one_mul]
  unfold RepArgs.ofCoords RepArgs.coords
  rw [e1, e2, e3, e4]

omit [NeZero N] in
theorem RepArgs.Represents.isBase {a : ℂ} {x : RepArgs N n j} {t : BdArgs N n j Y} (h : x.Represents G a W t) (hr : ∀ y, x.r y ∈ G.complexified) : x.IsBase G :=
  ⟨h.U_mem, h.K_mem, h.ψ_mem, h.skew, hr⟩

variable {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop}

/-- **A representative lies in a system** if the conditions `Q` hold near its parameters and make an open set of parameters a system. -/
theorem RepArgs.Represents.mem_sysDat {a : ℂ} {x : RepArgs N n j} {t : BdArgs N n j Y} (h : x.Represents G a W t) (hr : ∀ y, x.r y ∈ G.complexified)
    (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) {f : ScaleForms N n} {p : P} {Q : RepCoords hG n j → Prop} (hQ : ∀ᶠ z in 𝓝 (x.coords hG), Q z)
    (hS : ∀ O : Set (RepCoords hG n j), IsOpen O → (∀ z ∈ O, Q z) → 𝒮 f p x O) : t ∈ sysDat G Y W 𝒮 a f p := by
  obtain ⟨O, hO, hOo, hz⟩ := eventually_nhds_iff.1 hQ
  refine ⟨x, h, x, O, x.coords hG, hOo, h.isBase hr, hS O hOo hO, hz, fun y => ?_, RepArgs.ofCoords_coords h.A_mem h.p_mem hh⟩
  show ‖(0 : Mat)‖ < 1 / 1024
  rw [norm_zero]
  norm_num

/-- **The bounds of the outer fields hold near a representative.** -/
theorem RepArgs.SmallAt.eventually {g : ℝ} {i : Fin j} {f : ScaleForms N n} {e : Fin 4 × Site n} {x : RepArgs N n j} (hA : ∀ μ y, x.A μ y ∈ G.lieC)
    (hp : ∀ μ y, x.p μ y ∈ G.lieC) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC) (h : x.SmallAt hG g i f e) :
    ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).SmallAt hG g i f e := by
  have h1 : ContinuousAt (fun z : RepCoords hG n j => ‖(x.ofCoords z).field i e‖) (x.coords hG) := (RepArgs.analyticAt_field (x₀ := x) (x.coords hG)).continuousAt.norm
  have h2 : ‖(x.ofCoords (x.coords hG)).field i e‖ < 1 / 32 := by rw [RepArgs.ofCoords_coords hA hp hh]; exact h.h_le
  exact (h1.tendsto.eventually_lt_const h2).mono fun z hz => ⟨h.F_mem, h.F_le, hz⟩

end General

section Bounds

variable {S : SeqDom} {j : ℕ} {x : RepArgs N (SequenceAverages.N0 S) j} {ε : ℝ}

/-- **The bound of `A'` and its gradient holds near a representative** with a larger number. -/
theorem RepArgs.eventually_vector (hε : 0 < ε) (hA : ∀ μ y, x.A μ y ∈ G.lieC) {Ds : Set (Site (SequenceAverages.N0 S))} {n' : ℝ}
    (h : ∀ y ∈ Ds, vectorBlockSpacing S y * ‖fun μ => x.A μ y‖ +
      vectorBlockSpacing S y ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) x.U x.A q y‖ ≤ n') :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ y ∈ Ds, vectorBlockSpacing S y * ‖fun μ => (x.ofCoords z).A μ y‖ +
      vectorBlockSpacing S y ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) x.U (x.ofCoords z).A q y‖ ≤ n' + ε := by
  have cA : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (x.ofCoords z).A μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp continuous_fst))
  have eA : (x.ofCoords (x.coords hG)).A = x.A := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hA μ y)
  refine Filter.eventually_all.2 fun y => Filter.eventually_imp_distrib_left.2 fun hy => ?_
  have c1 : Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => vectorBlockSpacing S y * ‖fun μ => (x.ofCoords z).A μ y‖ +
      vectorBlockSpacing S y ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) x.U (x.ofCoords z).A q y‖ := by
    refine (continuous_const.mul (continuous_pi fun μ => cA μ y).norm).add (continuous_const.mul (continuous_pi fun q => ?_).norm)
    exact (((continuous_const.mul (cA q.2 _)).mul continuous_const).sub (cA q.2 y)).const_smul (PairConcrete.aC S)⁻¹
  refine ((c1.tendsto (x.coords hG)).eventually_lt_const (u := n' + ε) ?_).mono fun z hz => le_of_lt hz
  rw [eA]
  linarith only [h y hy, hε]

/-- **The bound of `A'` and of its gradient at the plaquettes of a set holds near a representative** with a larger number. -/
theorem RepArgs.eventually_formBound (hε : 0 < ε) (hA : ∀ μ y, x.A μ y ∈ G.lieC) {Ds : Set (Site (SequenceAverages.N0 S))} {n' : ℝ}
    (h : FormBoundOn S Ds x.U x.A n') : ∀ᶠ z in 𝓝 (x.coords hG), FormBoundOn S Ds x.U (x.ofCoords z).A (n' + ε) := by
  have cA : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (x.ofCoords z).A μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp continuous_fst))
  have eA : (x.ofCoords (x.coords hG)).A = x.A := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hA μ y)
  have c0 : ∀ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => vectorBlockSpacing S y * ‖fun μ => (x.ofCoords z).A μ y‖ := fun y =>
    continuous_const.mul (continuous_pi fun μ => cA μ y).norm
  refine Filter.eventually_all.2 fun y => Filter.eventually_imp_distrib_left.2 fun hy => Filter.Eventually.and ?_ (Filter.eventually_all.2 fun μ =>
    Filter.eventually_all.2 fun ν => Filter.eventually_imp_distrib_left.2 fun hP => ?_)
  · refine (((c0 y).tendsto (x.coords hG)).eventually_lt_const (u := n' + ε) ?_).mono fun z hz => le_of_lt hz
    rw [eA]
    linarith only [(h y hy).1, hε]
  · have c1 : Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => vectorBlockSpacing S y * ‖fun μ => (x.ofCoords z).A μ y‖ +
        vectorBlockSpacing S y ^ 2 * ‖Transports.gradU (PairConcrete.aC S) x.U (x.ofCoords z).A (μ, ν) y‖ :=
      (c0 y).add (continuous_const.mul ((((continuous_const.mul (cA ν _)).mul continuous_const).sub (cA ν y)).const_smul (PairConcrete.aC S)⁻¹).norm)
    refine ((c1.tendsto (x.coords hG)).eventually_lt_const (u := n' + ε) ?_).mono fun z hz => le_of_lt hz
    rw [eA]
    linarith only [(h y hy).2 μ ν hP, hε]

/-- **The bounds of the second entry hold near a representative** with a larger number; the forms `K` and `ψ` are constant. -/
theorem RepArgs.eventually_localSize (hε : 0 < ε) (hp : ∀ μ y, x.p μ y ∈ G.lieC) {Yt : Set (Tor (ellT S.L S.mT))} {βd γ₀ : ℝ}
    (h : LocalSizeAt Yt x.U βd γ₀ x.K x.ψ x.p) : ∀ᶠ z in 𝓝 (x.coords hG), LocalSizeAt Yt x.U βd (γ₀ + ε) x.K x.ψ (x.ofCoords z).p := by
  have cp : ∀ μ y, Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => (x.ofCoords z).p μ y := fun μ y =>
    continuous_subtype_val.comp ((continuous_apply y).comp ((continuous_apply μ).comp (continuous_fst.comp continuous_snd)))
  have ep : (x.ofCoords (x.coords hG)).p = x.p := funext fun μ => funext fun y => WalkFamilies.projC_of_mem hG (hp μ y)
  have H2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ y μ, IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ y → vectorBlockSpacing S y ^ 3 * ‖(x.ofCoords z).p μ y‖ ≤ γ₀ + ε := by
    refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun μ => Filter.eventually_imp_distrib_left.2 fun hy => ?_
    have c2 : Continuous fun z : RepCoords hG (SequenceAverages.N0 S) j => vectorBlockSpacing S y ^ 3 * ‖(x.ofCoords z).p μ y‖ := continuous_const.mul (cp μ y).norm
    refine ((c2.tendsto (x.coords hG)).eventually_lt_const (u := γ₀ + ε) ?_).mono fun z hz => le_of_lt hz
    rw [ep]
    linarith only [(h y hy.1.1).2.2.2.2 μ hy, hε]
  refine H2.mono fun z h2 y hy => ?_
  obtain ⟨s1, s2, s3, s4, -⟩ := h y hy
  have hε' : γ₀ ≤ γ₀ + ε := le_add_of_nonneg_right hε.le
  exact ⟨fun μ ν hμ hP => (s1 μ ν hμ hP).trans hε', s2.trans hε', s3.trans hε', s4.trans hε', h2 y⟩

/-- **The bounds of a step's argument hold near a representative** with larger numbers for the forms `A'` and `p`; the gauge field and the forms `K`, `ψ` are constant. -/
theorem IsStepArg.eventually {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} (hε : 0 < ε) (hA : ∀ μ y, x.A μ y ∈ G.lieC) (hp : ∀ μ y, x.p μ y ∈ G.lieC)
    (h : IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p) :
    ∀ᶠ z in 𝓝 (x.coords hG), IsStepArg hG S Yt Ys βd t (n' + ε) (γ₀ + ε) x.U (x.ofCoords z).A x.K x.ψ (x.ofCoords z).p := by
  filter_upwards [RepArgs.eventually_formBound hε hA h.vector, RepArgs.eventually_localSize hε hp h.second] with z h1 h2
  exact ⟨h.plaq, h.current, h1, h2⟩

end Bounds

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **`cor:step-argument-admissible` near a representative**: the quadruples `q_s`, `|s| ≤ B`, of the arguments near a representative with the bounds of a step's
argument are admissible, on one neighbourhood for all `s` and all sets. -/
theorem exists_eventually_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
      ∀ {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
        {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD),
      S.L = R₀.L → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
      ∀ {Ysh : Set (Tor (ellT S.L S.mT))}, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh → ∀ {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mw F.RW ΩD W →
      ∀ {j : ℕ} {x : RepArgs N (SequenceAverages.N0 (TT)) j}, x.IsBase G → x.LieForms G → ∀ {t n' γ₀ : ℝ},
        IsStepArg hG S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W) (Ysh ∩ latSupport S W) βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
      ∀ {B : ℝ}, 0 ≤ B →
        2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + B) * n' < F.cGam' →
        16 * (S.L : ℝ) ^ 3 * (1 + B) * γ₀ < γ →
      ∀ᶠ z in 𝓝 (x.coords hG), ∀ s : ℂ, ‖s‖ ≤ B → ∀ X : Set (Site (SequenceAverages.N0 (TT))), X ⊆ RetainedSmallField.fineSet S Ysh →
        (∀ μ y, y ∈ X → y + unit _ μ ∈ X → IsInteriorBond S (RetainedSmallField.fineSet S Ysh) μ y) →
        WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) X (WalkFamilies.pt hG x.U (mixW hG s ((x.ofCoords z).quadCoord hG))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, H⟩ := exists_stepArg_admissible G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro rM F S n hj mw hmw hC γ CD ΩD _ A hL hΩ hT hm₁ c0 c1 c2 c3 c4 hγ hβ βd hββ hβd Ysh hY W hW j x hb hl t n' γ₀ h n1 B hB n2 n3
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hB1 : 0 < 1 + B := by linarith only [hB]
  -- room in the two strict conditions
  obtain ⟨ε, hε, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + B) * (n' + ε) < F.cGam' ∧
      16 * (S.L : ℝ) ^ 3 * (1 + B) * (γ₀ + ε) < γ := by
    have c2' : Continuous fun ε : ℝ => 2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + B) * (n' + ε) := by
      fun_prop
    have c3' : Continuous fun ε : ℝ => 16 * (S.L : ℝ) ^ 3 * (1 + B) * (γ₀ + ε) := by fun_prop
    have h1 := (c2'.tendsto 0).eventually_lt_const (u := F.cGam') (by rw [add_zero]; exact n2)
    have h2 := (c3'.tendsto 0).eventually_lt_const (u := γ) (by rw [add_zero]; exact n3)
    obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    exact ⟨ε, h5, h3, h4⟩
  filter_upwards [IsStepArg.eventually (S := S) hε hl.1 hl.2 h] with z hz s hs X hX hXi
  by_cases hq : ∃ q r, (toDomainsDirichlet _ A.hM A.hR A.hD).InD q ∧ r ≤ F.RW ∧ enl q (r + 9) ⊆ X
  · obtain ⟨q, r, hq, hr, hqX⟩ := hq
    have hsub : enl q 9 ⊆ RetainedSmallField.fineSet S (Ysh ∩ latSupport S W) := fun y hy =>
      ⟨hX (hqX (tcube_mono _ q.1 _ (Nat.le_add_left 9 r) hy)), ef_mem_latSupport.2 (hW.enl_subset hq (Nat.zero_le _) hy)⟩
    obtain ⟨-, hn', hγ₀⟩ := argument_signs hG A.hD (Nat.le_of_succ_le hj) A.size hq hsub x.U (x.ofCoords z).A x.K x.ψ (x.ofCoords z).p hz.plaq hz.vector hz.second
    have hs1 : 1 + ‖s‖ ≤ 1 + B := by linarith only [hs]
    exact H A hL hΩ hT hm₁ c0 c1 c2 c3 c4 hγ hβ hββ hβd hY hW (hb.ofCoords z) (RepArgs.lieForms_ofCoords z) hz n1 s
      ((add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)) hn') _).trans_lt e2)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (by positivity)) hγ₀).trans_lt e3) hX hXi
  · exact fun q r hq' hr hqX => absurd ⟨q, r, hq', hr, hqX⟩ hq

end CoreLean.WilsonLoop

end
