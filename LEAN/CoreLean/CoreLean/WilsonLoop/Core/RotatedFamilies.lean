module

public import CoreLean.WilsonLoop.Core.ConstructionFamilies

/-!
# The rotated pairs of a family

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `prop:lumped-rotations`(iv), first clause: "along a
family of pairs `P` of `def:evaluation-pairs` and a holomorphic family of functions `g` which
satisfy these hypotheses with one number `ν`, the pairs `P^w` form a family of that definition".
The formation of the pairs is fixed along the family, and with it the gauge field `U` and the gauges
of the sets `S_y`; so `λ_σ` is a holomorphic function of the parameter, and the pairs `P^w` are
formed by a holomorphic family of twists.  Their real point is that of the family.

## Main statements

* `IsRotationSetting.norm_rotationTwist_add_lt`: the values of `λ_σ` at the two ends of a bond, the
  second one transported by the pair, are small, at every bond of the torus.
* `isForm0Family_rotationTwist`, `isForm1Family_twistField`: along a family of pairs and rotations
  the `0`-forms `λ_σ` and the fields `𝐀` of the twists are families.
* `IsConstructionFamily.rotate`: **the rotated pairs form a family** of the kind (v), with the real
  point of the family of the pairs, in the sets with the radii `θρ`.
* `IsConstructionFamily.rotate_movedFormOn`: the same over a family of the kinds (i)–(iv) with small
  fields of the move, where the field of the move is the logarithm of `e^{ia₀𝐀}e^{ia₀𝔄}`.
* `IsConstructionFamily.rotate_of_isValidForFactorField`: the same for the radii of
  `lem:factor-field`(ii), for which the fields of the move are small.
* `IsConstructionFamily.rotate_of_isRoot`: the same over a family of the kinds (i) and (ii), where
  no bound is asked.

## Implementation notes

* The gauges `v` of the sets `S_y` and the number `ν` do not depend on the parameter; the gauges
  come from the condition (E2), which concerns the fixed gauge field alone.  The forms of the pairs
  in `IsRotationSetting` exist pointwise.
* That `λ_σ` is an admitted twist is a hypothesis on the class `𝓚.twist`, a parameter here.
* The remaining clauses of (iv), on the term `𝖥_X`, are outside this module.

## References

* Core `prop:lumped-rotations`, `lem:twist-interpolation`, `lem:membership-twist`,
  `def:evaluation-pairs`, `lem:real-point`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {hj : j ≤ C.k}
  {X : Finset (Site C.size)} {U : SupportField G X} {𝒜 : Finset (Site C.size)}
  {v : Site C.size → Site C.size → G.carrier} {r ν : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The two values of `λ_σ` at a bond are small**, the second one transported by the configuration
of the pair (Core `prop:lumped-rotations`(ii)).  Off the bonds of `X` the configuration is `1`. -/
theorem IsRotationSetting.norm_rotationTwist_add_lt {q : PairOn N X} {A' : Form1 N C.size}
    {E : SecondEntryForms N C.size} {g : Site C.size → GLN}
    (h : IsRotationSetting P R Ω j hj q U A' E 𝒜 v g r ν) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1) (μ : Fin 4) (x : Site C.size) :
    ‖C.rotationTwist j 𝒜 v g x‖ +
      ‖Ad (q.toConfig μ x) (C.rotationTwist j 𝒜 v g (x + unit _ μ))‖ < 1 / 10 := by
  by_cases hb : (μ, x) ∈ bondsIn X
  · obtain ⟨_, _, _, _, hx, ht⟩ := h.exists_isTwistableOn hL hρ₁ hρ₂ (mem_bondsIn.1 hb).1
    have := ht.norm_le h.rep.toConfig_eq hb hx
    linarith [this.1, this.2]
  · have hn (y) : ‖C.rotationTwist j 𝒜 v g y‖ ≤ 2 * ν :=
      (Scales.hasTwistBoundsOn_rotationTwist (X := ∅) hj hL h.mem_range (by simp [bondsIn]) h.gauge
        h.nonneg (h.le_radius.trans h.isExponentRadius.le_half) h.bound).norm_le y (Set.mem_univ y)
    have hq : q.toConfig μ x = 1 := by simp [PairOn.toConfig, hb]
    rw [hq, Ad_one]
    linarith [hn x, hn (x + unit _ μ), h.mul_le_ρ₂]

section Families

variable {ι : Type*} [Finite ι] {F : FormationDomain ι} {φ : (ι → ℂ) → PairOn N X}
  {g : (ι → ℂ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **Along a holomorphic family of rotations `λ_σ` is a family of `0`-forms** (Core
`prop:lumped-rotations`(i), (iv)): holomorphic, and with values in `𝔤` where `g` has its values in
`G`. -/
theorem isForm0Family_rotationTwist
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j) :
    IsForm0Family G F fun z ↦ C.rotationTwist j 𝒜 v (g z) := by
  have := Fintype.ofFinite ι
  refine .of_analyticAt (fun z hz ↦ ?_) (fun z hz hzr x ↦ ?_) <;> obtain ⟨_, _, hz'⟩ := h z hz
  · exact analyticAt_pi_iff.2 <| Scales.analyticAt_rotationTwist_of_analyticAt
      (fun y hy ↦ (hg y hy).analyticOnNhd_of_finiteDimensional F.isOpen z hz)
      (by linarith [hz'.le_radius, hz'.isExponentRadius.le_half]) hz'.bound
  · exact Scales.rotationTwist_mem_lie hj hL hz'.mem_range hz'.isExponentRadius hz'.le_radius
      hz'.bound (hgr z hz hzr) x

/-- **Along a family of pairs and rotations the fields `𝐀` with `𝐔^w = e^{ia₀𝐀}𝐔` are a family of
`1`-forms** (Core `lem:membership-twist`(i), `prop:lumped-rotations`(iv)). -/
theorem isForm1Family_twistField (hφ : PairOn.IsFormationFamily G F φ)
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1) :
    IsForm1Family G F fun z ↦
      twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z)) := by
  have := Fintype.ofFinite ι
  have hlam := isForm0Family_rotationTwist h hg hgr hL
  refine .of_analyticAt (fun z hz μ x ↦ ?_) (fun z hz hzr μ x ↦ ?_) <;>
    obtain ⟨_, _, hz'⟩ := h z hz
  · have hl := analyticAt_pi_iff.1 (hlam.analyticOnNhd z hz)
    exact analyticAt_twistField_of_analyticAt (hl _) (hl _)
      (PairOn.analyticAt_toConfig (hφ.analyticOnNhd z hz) μ x)
      ((hz'.norm_rotationTwist_add_lt hL hρ₁ hρ₂ μ x).trans (by linarith [Real.log_two_gt_d9]))
  · exact twistField_mem_lie P.setting.hG ((hφ.mem_of_star_eq z hz hzr).isGField_toConfig μ x)
      (hlam.mem_of_star_eq z hz hzr _) (hlam.mem_of_star_eq z hz hzr _)
      (hz'.norm_rotationTwist_add_lt hL hρ₁ hρ₂ μ x)

variable {𝓚 : ConstructionClasses C G} {𝓡 : 𝓚.RealRoots} {D : ℕ → Set (Finset (Site C.size))}
  {o : ℕ∞} {κ : ConstructionKind} {𝔄 𝔄' : (ι → ℂ) → Form1 N C.size} {p : PairOn N X}

/-- **Core `prop:lumped-rotations`(iv), first clause: the rotated pairs form a family.**  Along a
family of pairs `φ z` of `𝔈_j(X; θρ)` of one of the kinds (i)–(iv) and a holomorphic family of
functions `g z` on the points `𝒜`, with values in `G` at the real parameters, which satisfy the
hypotheses of the proposition with one number `ν` and the gauges `v` of the fixed gauge field `U`,
the pairs `(φ z)^w`, `w = e^{iλ_σ}`, are a family of twisted pairs of `𝔈_j(X; θρ)` over the family
`φ`, with the same real point.  `𝔄'` is a family of fields of the move of the rotated pairs, which
is given on the bonds of `X` by the logarithm and is any family off them.  For small `𝔄` one is the
canonical field (`IsConstructionFamily.rotate_movedFormOn`). -/
theorem IsConstructionFamily.rotate (hF : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p)
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1)
    (hs : ∀ z ∈ F, HasScaledConditions P Ω R κ j (φ z) U (𝔄 z)) (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k) (hκ : κ ≠ .twisted)
    (h𝓚 : ∀ z ∈ F, C.rotationTwist j 𝒜 v (g z) ∈ 𝓚.twist j X U) (h𝔄F : IsForm1Family G F 𝔄')
    (h𝔄 : ∀ z ∈ F, IsLogMoveField (C.spacing 0) X
      (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z) (𝔄' z)) :
    IsConstructionFamily P D R 𝓡 F o .twisted Ω j X
        (fun z ↦ (φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U 𝔄' p ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .twisted j
        ((φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U (𝔄' z) := by
  have ht (z) (hz : z ∈ F) := (h z hz).elim fun _ h' ↦ h'.elim fun _ h' ↦
    h'.isConstructionPair hL hρ₁ hρ₂ (hF.isConstructionPair hz) (hs z hz) hc hR hκ (h𝓚 z hz)
      (h𝔄 z hz)
  refine ⟨?_, fun z hz ↦ (ht z hz).2⟩
  have hspec (z) (hz : z ∈ F) := (h z hz).elim fun _ h' ↦ h'.elim fun _ h' ↦
    And.intro (h'.twistField_spec hL hρ₁ hρ₂) h'.mul_le_ρ₂
  have e := SupportField.restrict_extend 1 U
  have key := IsConstructionFamily.step (X := X) (j := j) (κ := .twisted) (Ω := Ω) (𝔄 := 𝔄')
    (φ := fun z ↦ (φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x))
    (fun z ↦ twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z)))
    (fun z ↦ C.rotationTwist j 𝒜 v (g z)) hF Subset.rfl
    (isForm1Family_twistField hF.isFormationFamily h hg hgr hL hρ₁ hρ₂)
    (isForm0Family_rotationTwist h hg hgr hL) h𝔄F nofun
    (fun z hz ↦ .twisted hκ (e.symm ▸ h𝓚 z hz) (hspec z hz).1.1 (hspec z hz).1.2.1
      (e.symm ▸ (hspec z hz).1.2.2.mono_const (hspec z hz).2))
    fun z hz ↦
      { le := le_rfl
        label := fun _ _ ↦ Subset.rfl
        dom := (hF.isConstructionPair hz).mem_domains
        explicit := e.symm ▸ (ht z hz).1.hasExplicitConditions
        field := h𝔄 z hz
        base := fun _ ↦ e.symm ▸ (ht z hz).1.hasBaseCurrentConditions hc hR }
  rwa [e] at key

/-- **`prop:lumped-rotations`(iv), first clause, with the canonical field of the move**: over a
family of the kinds (i)–(iv) whose fields of the move satisfy `a₀‖𝔄‖ ≤ 1/32` on the bonds of `X`,
the logarithms of `e^{ia₀𝐀}e^{ia₀𝔄}` are a family of fields of the move of the rotated pairs.

For the radii of `lem:factor-field`(ii) the bound holds along every family
(`IsConstructionFamily.rotate_of_isValidForFactorField`).  Here nothing is asked of the radii `ρ₀`
and of the ratio of `ρ₂` and `ρ₀`. -/
theorem IsConstructionFamily.rotate_movedFormOn
    (hF : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p)
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1)
    (hs : ∀ z ∈ F, HasScaledConditions P Ω R κ j (φ z) U (𝔄 z)) (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k) (hκ : κ ≠ .twisted)
    (h𝓚 : ∀ z ∈ F, C.rotationTwist j 𝒜 v (g z) ∈ 𝓚.twist j X U)
    (h𝔄 : ∀ z ∈ F, ∀ b ∈ bondsIn X, C.spacing 0 * ‖𝔄 z b.1 b.2‖ ≤ 1 / 32) :
    IsConstructionFamily P D R 𝓡 F o .twisted Ω j X
        (fun z ↦ (φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (fun z ↦ movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) p ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .twisted j
        ((φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) :=
  hF.rotate h hg hgr hL hρ₁ hρ₂ hs hc hR hκ h𝓚
    (isForm1Family_movedFormOn P.setting.hG (C.spacing_pos 0)
      (isForm1Family_twistField hF.isFormationFamily h hg hgr hL hρ₁ hρ₂) hF.isForm1Family
      fun z hz ↦ let ⟨_, _, h'⟩ := h z hz; h'.norm_twistField_add_lt hL hρ₁ hρ₂ (h𝔄 z hz))
    fun z hz ↦ let ⟨_, _, h'⟩ := h z hz; h'.isLogMoveField_movedFormOn hL hρ₁ hρ₂ (h𝔄 z hz)

/-- **`prop:lumped-rotations`(iv), first clause, for radii with the hypotheses of
`lem:factor-field`(ii)**: over a family of the kinds (i)–(iv) the rotated pairs form a family of
twisted pairs, with the logarithms of `e^{ia₀𝐀}e^{ia₀𝔄}` as fields of the move.  The fields of the
move of the family are small by `eq:factor-field`
(`IsConstructionPair.spacing_zero_mul_norm_moveField_le`), at every parameter. -/
theorem IsConstructionFamily.rotate_of_isValidForFactorField
    (hF : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p)
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64)
    (hs : ∀ z ∈ F, HasScaledConditions P Ω R κ j (φ z) U (𝔄 z)) (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k) {β₀ c : ℝ} (hR' : R.IsValidForFactorField β₀ c C.k)
    (hκ : κ ≠ .twisted) (h𝓚 : ∀ z ∈ F, C.rotationTwist j 𝒜 v (g z) ∈ 𝓚.twist j X U) :
    IsConstructionFamily P D R 𝓡 F o .twisted Ω j X
        (fun z ↦ (φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (fun z ↦ movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) p ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .twisted j
        ((φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) :=
  hF.rotate_movedFormOn h hg hgr hL hρ₁ ((hR'.ρ₂_le hj).trans (by norm_num)) hs hc hR hκ h𝓚
    fun _ hz ↦ (hF.isConstructionPair hz).spacing_zero_mul_norm_moveField_le hR'

/-- **`prop:lumped-rotations`(iv), first clause, over a family of the kinds (i) and (ii)**, whose
field of the move is zero, so that no bound of it is asked.  The field of the move of the rotated
pairs is the canonical one, as in `IsConstructionFamily.rotate_movedFormOn`, with `𝔄 z = 0`. -/
theorem IsConstructionFamily.rotate_of_isRoot
    (hF : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) (hκ : κ.IsRoot)
    (h : ∀ z ∈ F, ∃ A' E, IsRotationSetting P R Ω j hj (φ z) U A' E 𝒜 v (g z) r ν)
    (hg : ∀ y ∈ 𝒜, DifferentiableOn ℂ (fun z ↦ (g z y : Mat)) F)
    (hgr : ∀ z ∈ F, star z = z → ∀ y ∈ 𝒜, g z y ∈ G.carrier) (hL : 7 ≤ C.L ^ j)
    (hρ₁ : ∀ i ≤ j, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ j ≤ 1)
    (hs : ∀ z ∈ F, HasScaledConditions P Ω R κ j (φ z) U (𝔄 z)) (hc : 𝓚.HasRootCurrents P)
    (hR : R.IsValidForBaseCurrent P.β C.L C.k)
    (h𝓚 : ∀ z ∈ F, C.rotationTwist j 𝒜 v (g z) ∈ 𝓚.twist j X U) :
    IsConstructionFamily P D R 𝓡 F o .twisted Ω j X
        (fun z ↦ (φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (fun z ↦ movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) p ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .twisted j
        ((φ z).gauge fun x ↦ expU (I • C.rotationTwist j 𝒜 v (g z) x)) U
        (movedFormOn (C.spacing 0) X
          (twistField (C.spacing 0) (φ z).toConfig (C.rotationTwist j 𝒜 v (g z))) (𝔄 z)) :=
  hF.rotate_movedFormOn h hg hgr hL hρ₁ hρ₂ hs hc hR (by rcases hκ with rfl | rfl <;> simp) h𝓚
    fun z hz b _ ↦ by
      rw [(hF.isConstructionPair hz).moveField_eq_zero hκ]
      simp

end Families

end CoreLean.WilsonLoop
