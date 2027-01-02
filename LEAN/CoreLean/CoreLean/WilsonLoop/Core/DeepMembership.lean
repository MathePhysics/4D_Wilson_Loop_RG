module

public import CoreLean.WilsonLoop.Core.EvaluationRoots
public import CoreLean.WilsonLoop.Core.Formations
public import CoreLean.WilsonLoop.Core.InteriorReading
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

@[expose] public section

/-!
# Pairs with fixed radii on a domain of a finer scale

`prop:deep-membership` (Core, `BALABAN_CORE.tex`). The sets `𝔈°_m(X̂; ρ̄)` are formed with radii `r̄₀`, `r̄₁`, `r̄₂ = c̄r̄₀` which are fixed
numbers, on interior domains, with the kinds (i), (iii), and (iv) only, from roots of three forms: the trivial pair and the minimisers of two
forms, which are the class `𝓡₀`, and the restrictions of the pairs of the sets with the radii `ρ` (`DeepFormed`). Restricted to a domain of a
scale which is finer by at least `D` steps, with `L^{-D}r̄₀ ≤ θρ_{0,j}`, `L^{-D}r̄₁ ≤ θρ_{1,j}`, `L^{-D}r̄₂ ≤ ρ_{2,j}`, they are pairs of the
sets with the radii `θρ`, formed in the same way with the scale of every move and of every free field lowered by `D`
(`DeepFormed.restrict_inSet`). For the constant radii themselves the restriction stays in the set (`DeepFormed.restrict_const`).

A domain `X̂` which is a union of cubes of a scale is one of cubes of every finer scale, so that the pair over which a move is made is
restricted in its scale and not in its domain.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The radii which are fixed numbers, `r̄₀`, `r̄₁`, and `r̄₂ = c̄r̄₀`, with the other numbers of `ρ`. The constant `C_α` of `eq:step-condition` is the least
one which the Core admits for these radii, `max(1, r̄₀/r̄₁)`, so that the validity of the fixed radii does not ask for `r̄₀ ≤ r̄₁`. -/
def StepRadii.const (ρ : StepRadii) (r₀ r₁ c : ℝ) : StepRadii :=
  { ρ with Cα := max 1 (r₀ / r₁), c := c, ρ₀ := fun _ => r₀, ρ₁ := fun _ => r₁ }

/-- For `r̄₀ ≤ r̄₁` the constant `C_α` of the fixed radii is one. -/
theorem StepRadii.const_Cα_of_le (ρ : StepRadii) {r₀ r₁ : ℝ} (c : ℝ) (h₁ : 0 ≤ r₁) (h : r₀ ≤ r₁) : (ρ.const r₀ r₁ c).Cα = 1 :=
  max_eq_left (div_le_one_of_le₀ h h₁)

omit [NeZero N] in
/-- **An interior domain**: every point within the distance `20Ma_m` of it lies in the domain `Ω_m` of the label. -/
def PairData.IsInterior (P : PairData S N) : Prop :=
  ∀ x ∈ P.X, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k P.j) → z ∈ P.Ω P.j

/-- **The formations of the sets `𝔈°_m(X̂; ρ̄)`.** The last kind is the move of a root of the third form at its own scale. The Core forms a pair with a
free field over the roots of the first two forms only, but uses it over a root of the third form in `lem:minimiser-moves`(iv) (`FINDINGS.md`, F624); the
moved pair there has the second entry `eq:moved-pair`, and is of this kind. -/
inductive DeepFormed {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (r : Root S N) :
    Bool → PairData S N → PairData S N → Prop
  | root {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} : r ∈ 𝓡₀ → IsBelow r.P j Ω X →
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false (r.P.restrict j Ω X) (r.R.restrict j Ω X)
  | third {tw : Bool} {P R : PairData S N} {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} : Formed.InSet Q ρ 𝓡 .large r tw P R →
      IsBelow P j Ω X → DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw (P.restrict j Ω X) (R.restrict j Ω X)
  | moved {tw : Bool} {P R : PairData S N} {n j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {A : Forms}
      {ψ' : Form0 N (SequenceAverages.N0 S)} : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R → P.IsExplicit Q (ρ.const r₀ r₁ c) .large →
      P.IsInterior → P.j = n + 1 → j ≤ n → IsBelow P j Ω X → IsMoveField Q n X P.U ((ρ.const r₀ r₁ c).ρ₂ n) A ψ' →
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false (P.move hG j Ω X A ψ') (R.restrict j Ω X)
  | free {i j : ℕ} {Ω' Ω : ℕ → Set Torus} {X' X : Set Torus} {A J : Forms} : r ∈ 𝓡₀ → IsBelow r.P i Ω' X' →
      (r.P.restrict i Ω' X').IsExplicit Q (ρ.const r₀ r₁ c) .large → (r.P.restrict i Ω' X').IsInterior →
      IsBelow (r.P.restrict i Ω' X') j Ω X → IsFreeField Q (ρ.const r₀ r₁ c) i X r.P.U A J →
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false ⟨j, Ω, X, MovedPlaquette.move r.P.Ub A (a0 S), J, r.P.U⟩ ((r.R.restrict j Ω X).withSecond 0)
  | movedThird {tw : Bool} {P R : PairData S N} {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)} :
      Formed.InSet Q ρ 𝓡 .large r tw P R → P.IsInterior → IsBelow P j Ω X → IsMoveField Q P.j X P.U ((ρ.const r₀ r₁ c).ρ₂ P.j) A ψ' →
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false (P.move hG j Ω X A ψ') (R.restrict j Ω X)

/-- **The numbers of `prop:deep-membership`** at the scales from `j₀` on (`eq:deep-membership`). -/
structure IsDeepRadii (S : SeqDom) (ρ : StepRadii) (r₀ r₁ c : ℝ) (D j₀ : ℕ) : Prop where
  one_le : 1 ≤ D
  r₀_nonneg : 0 ≤ r₀
  r₁_nonneg : 0 ≤ r₁
  c_nonneg : 0 ≤ c
  mono₀ : Monotone ρ.ρ₀
  mono₁ : Monotone ρ.ρ₁
  le₀ : r₀ / (S.L : ℝ) ^ D ≤ ρ.θ * ρ.ρ₀ j₀
  le₁ : r₁ / (S.L : ℝ) ^ D ≤ ρ.θ * ρ.ρ₁ j₀
  le₂ : c * r₀ / (S.L : ℝ) ^ D ≤ ρ.ρ₂ j₀

/-- **The step on the minimisers**: the restriction of a root of the first two forms on an interior domain of scale `m` to a domain of a scale
`j` with `j + D ≤ m` is a root for the radii `ρ`, with the same bases. -/
def AreDeepRoots (𝓡 𝓡₀ : Set (Root S N)) (D j₀ : ℕ) : Prop :=
  ∀ r ∈ 𝓡₀, ∀ {m : ℕ} {Ω : ℕ → Set Torus} {X' : Set Torus}, IsBelow r.P m Ω X' → (r.P.restrict m Ω X').IsInterior →
    ∀ {j : ℕ} {X : Set Torus}, X ⊆ X' → j₀ ≤ j → j + D ≤ m →
      (⟨r.P.restrict j Ω X, r.W, r.R.restrict j Ω X, r.WR⟩ : Root S N) ∈ 𝓡

section

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ 𝓒 : Set (Root S N)} {r : Root S N} {tw : Bool}
  {P R : PairData S N} {D j₀ : ℕ}

theorem DeepFormed.label (h : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R) : P.Ω 0 = Set.univ ∧ ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i := by
  cases h with
  | root _ hb | third _ hb | moved _ _ _ _ _ hb _ | free _ _ _ _ hb _ | movedThird _ _ hb _ => exact ⟨hb.zero, hb.anti⟩

/-- An interior domain lies in the domains of all scales up to its own. -/
theorem PairData.IsInterior.subset_Ω (hint : P.IsInterior) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) {i : ℕ} (hi : i ≤ P.j) : P.X ⊆ P.Ω i := by
  have hself : ∀ x ∈ P.X, x ∈ P.Ω P.j := fun x hx => hint x hx x (by
    rw [dist_self]; have := Lattices.sp_pos (k := S.k) S.Lpos P.j; positivity)
  have hsub : ∀ {i}, i ≤ P.j → P.Ω P.j ⊆ P.Ω i := fun {i} hi => by
    have : ∀ t, i + t ≤ P.j → P.Ω (i + t) ⊆ P.Ω i := fun t => by
      induction t with
      | zero => exact fun _ => subset_rfl
      | succ t ih => exact fun ht => (hanti (i + t) (by omega)).trans (ih (by omega))
    have h := this (P.j - i) (by omega)
    rwa [show i + (P.j - i) = P.j by omega] at h
  exact fun x hx => hsub hi (hself x hx)

/-- **The comparison of the layers on an interior domain**: all its sites lie in the one layer of the scale of the pair. -/
theorem layerLe_const (hρ : ρ.IsValid N S.L) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hint : P.IsInterior) {t : ℝ} (ht : 0 ≤ t) :
    LayerLe P.Ω (fun _ => Set.univ) P.j P.j P.X (fun i => (ρ.const r₀ r₁ c).factor .large P.j i * t) fun _ => 1 * t := by
  intro x hx l m hl hm
  have el : l = P.j := by
    by_contra hc
    exact hl.notMem (by have := hl.le; omega) (Set.mem_univ _)
  have em : m = P.j := by
    by_contra hc
    have hlt : m < P.j := by have := hm.le; omega
    exact hm.notMem hlt (hint.subset_Ω hanti (by omega) hx)
  subst el
  rw [em]
  exact ⟨le_rfl, fun k _ T _ hT => hT.trans (mul_le_mul_of_nonneg_right (hρ.factor_mem .large le_rfl).2 ht)⟩

/-- **The explicit conditions for given forms** of the restriction, by `lem:deep-restriction`. -/
theorem ExplicitConditions.deep_interior {βd : ℝ} (hβd : 0 ≤ βd) (hρ : ρ.IsValid N S.L) (hD : IsDeepRadii S ρ r₀ r₁ c D j₀)
    (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hint : P.IsInterior) {j : ℕ} {X : Set Torus}
    (hX : X ⊆ P.X) (hj : j₀ ≤ j) (hjD : j + D ≤ P.j) {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd P.Ω P.j P.X ((ρ.const r₀ r₁ c).factor .large P.j) (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ
      P.Ub P.J P.U A' K ψ p) :
    ExplicitConditions S G βd P.Ω j X (ρ.factor .strict j) ρ.ρ₀ ρ.ρ₁ ρ.CJ P.Ub P.J P.U A' K ψ p := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hjm : j < P.j := by have := hD.one_le; omega
  have hpow : ∀ {t : ℝ}, 0 ≤ t → t / (S.L : ℝ) ^ (P.j - j) ≤ t / (S.L : ℝ) ^ D := fun ht =>
    div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  have h₀ := (hpow hD.r₀_nonneg).trans (hD.le₀.trans (mul_le_mul_of_nonneg_left (hD.mono₀ hj) hθ))
  have h₁ := (hpow hD.r₁_nonneg).trans (hD.le₁.trans (mul_le_mul_of_nonneg_left (hD.mono₁ hj) hθ))
  have hq' := hq.restrict hβd (Ω := fun _ => Set.univ) (j := P.j) (d := fun _ => 1) (ρ₀ := fun _ => r₀) (ρ₁ := fun _ => r₁) h0
    subset_rfl (layerLe_const hρ hanti hint hD.r₀_nonneg) (layerLe_const hρ hanti hint hD.r₁_nonneg) (layerLe_const hρ hanti hint (div_nonneg hD.r₀_nonneg (by linarith only [hρ.one_le_CJ] : 0 ≤ ρ.CJ)))
  exact hq'.deep hβd hρ.one_le_CJ hjm (fun i hi => hanti i (by omega)) hX (hX.trans (hint.subset_Ω hanti hjm.le)) hD.r₀_nonneg hD.r₁_nonneg h₀ h₁

/-- **The explicit conditions** of the restriction, by `lem:deep-restriction`. -/
theorem PairData.IsExplicit.deep (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (hD : IsDeepRadii S ρ r₀ r₁ c D j₀)
    (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hP : P.IsExplicit Q (ρ.const r₀ r₁ c) .large) (hint : P.IsInterior) {j : ℕ} {X : Set Torus}
    (hX : X ⊆ P.X) (hj : j₀ ≤ j) (hjD : j + D ≤ P.j) : (P.restrict j P.Ω X).IsExplicit Q ρ .strict := by
  have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hjm : j < P.j := by have := hD.one_le; omega
  obtain ⟨hE, A', K, ψ, p, hq⟩ := hP
  refine ⟨?_, A', K, ψ, p, hq.deep_interior Q.βd_pos.le hρ hD h0 hanti hint hX hj hjD⟩
  have h₀ : r₀ / (S.L : ℝ) ^ (P.j - j) ≤ ρ.θ * ρ.ρ₀ j :=
    (div_le_div_of_nonneg_left hD.r₀_nonneg (by have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
                                                positivity) (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega))).trans
      (hD.le₀.trans (mul_le_mul_of_nonneg_left (hD.mono₀ hj) hθ))
  refine LayerGauges.deep hL (zero_le_one.trans Q.one_le_Br) hjm hanti hX (fun x hx => hint x (hX hx)) hD.r₀_nonneg
    (mul_nonneg hθ (hρ.ρ₀_nonneg j)) h₀ fun B hB hBΩ => ?_
  have h := hE.box_top B hB hBΩ
  rwa [show (ρ.const r₀ r₁ c).gaugeFactor .large * (ρ.const r₀ r₁ c).ρ₀ P.j = r₀ from one_mul r₀] at h

/-- The requirement on the current of the base with larger radii. -/
theorem BaseCurrent.large (hρ : ρ.IsValid N S.L) {s : PairSize} {W : Cfg} (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i)
    (h : BaseCurrent hG Q ρ s P W) : BaseCurrent hG Q ρ .large P W := by
  obtain ⟨K, ψ, p, hq⟩ := h
  exact ⟨K, ψ, p, hq.mono Q.βd_pos.le h0 hanti (fun i _ => hρ.le_large s P.j i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg (by linarith only [hρ.one_le_CJ])⟩

/-- **The restriction of a pair of the sets on an interior domain to a lower scale** is a pair of the sets with the radii `θρ`: the gauges of (E2) on
the cubes of the lower scale are those of the cubes of the scale of the pair. -/
theorem Formed.InSet.restrict_interior (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (h : Formed.InSet Q ρ 𝓡 .large r tw P R) (hint : P.IsInterior) {m : ℕ}
    (hm : m < P.j) : Formed.InSet Q ρ 𝓡 .strict r tw (P.restrict m P.Ω P.X) (R.restrict m P.Ω P.X) := by
  have h1 := h.formed.shape.2.1
  have hb : IsBelow P m P.Ω P.X := ⟨hm.le, h1.zero, fun i hi => h1.anti i (hi.trans hm), fun _ _ => subset_rfl, subset_rfl⟩
  have hL1 : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hsize : lowerSize P.j m .large = .strict := ite_eq_left hm
  obtain ⟨hE, A', K, ψ, p, hq⟩ := h.explicit
  have hq' := hq.restrict_scale hL Q.βd_pos.le hρ hm.le h1.zero h1.anti hb.seq hb.set
  have hW := baseCurrent_restrict hL hρ h1.zero h1.anti h.base hb P.Ub P.J
  rw [hsize] at hq' hW
  refine ⟨h.formed.restrict hb, ⟨?_, A', K, ψ, p, hq'⟩, hW⟩
  have h2 := hE.box_top
  refine LayerGauges.deep hL (zero_le_one.trans Q.one_le_Br) hm h1.anti subset_rfl hint (r₀ := 1 * ρ.ρ₀ P.j)
    (mul_nonneg zero_le_one (hρ.ρ₀_nonneg _)) (mul_nonneg (show 0 ≤ ρ.θ by linarith only [hρ.half_le]) (hρ.ρ₀_nonneg m)) ?_ h2
  have hpow : (28 : ℝ) * 2 ^ (P.j - m) ≤ 2 * (S.L : ℝ) ^ (P.j - m) := by
    obtain ⟨t, ht⟩ : ∃ t, P.j - m = t + 1 := ⟨P.j - m - 1, by omega⟩
    rw [ht, pow_succ, pow_succ]
    have h3 : (2 : ℝ) ^ t ≤ (S.L : ℝ) ^ t := pow_le_pow_left₀ zero_le_two (by linarith only [hL1]) t
    have h4 := mul_le_mul h3 hL1 (by norm_num) (by positivity)
    linarith only [h4]
  have h5 := mul_le_mul_of_nonneg_right hpow (hρ.ρ₀_nonneg m)
  have h6 := hρ.growth₀ m P.j hm
  have h7 : 0 ≤ (S.L : ℝ) ^ (P.j - m) * ρ.ρ₀ m := mul_nonneg (by positivity) (hρ.ρ₀_nonneg m)
  have h8 := mul_le_mul_of_nonneg_right hρ.half_le h7
  rw [one_mul, div_le_iff₀ (by positivity)]
  show ρ.ρ₀ P.j ≤ ρ.θ * ρ.ρ₀ m * (S.L : ℝ) ^ (P.j - m)
  linarith only [h5, h6, h7, h8]

/-- **`prop:deep-membership`**: the restriction of a pair of `𝔈°_m(X̂; ρ̄)`, `X̂` interior, to `X ⊂ X̂` for a scale `j` with `j + D ≤ m` is a
pair of `𝔈_j(X; θρ)` with the same base. -/
theorem DeepFormed.restrict_inSet (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L)
    (hD : IsDeepRadii S ρ r₀ r₁ c D j₀) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒) (h𝓡₀ : AreDeepRoots 𝓡 𝓡₀ D j₀)
    (h : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R) (hP : P.IsExplicit Q (ρ.const r₀ r₁ c) .large) (hint : P.IsInterior) {j : ℕ} {X : Set Torus}
    (hX : X ⊆ P.X) (hj : j₀ ≤ j) (hjD : j + D ≤ P.j) :
    ∃ r' : Root S N, r'.W = r.W ∧ r'.WR = r.WR ∧ Formed.InSet Q ρ 𝓡 .strict r' tw (P.restrict j P.Ω X) (R.restrict j P.Ω X) := by
  have hD1 := hD.one_le
  have hs0 := fun i => Lattices.sp_pos (k := S.k) S.Lpos i
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  -- the ratio of the units of two scales with the difference `D`
  have hratio : ∀ i, D ≤ i → sp S.L S.k (i - D) / sp S.L S.k i = ((S.L : ℝ) ^ D)⁻¹ := fun i hi => by
    have e : sp S.L S.k i = sp S.L S.k (i - D) * (S.L : ℝ) ^ D := by
      simp only [sp]; rw [show (S.L : ℝ) ^ i = (S.L : ℝ) ^ (i - D) * (S.L : ℝ) ^ D by rw [← pow_add]; congr 1; omega]; ring
    rw [e, div_mul_cancel_left₀ (hs0 _).ne']
  have h₂ : ∀ i, D ≤ i → j₀ ≤ i - D → sp S.L S.k (i - D) / sp S.L S.k i * (c * r₀) ≤ ρ.ρ₂ (i - D) := fun i hi hji => by
    rw [hratio i hi, inv_mul_eq_div]
    exact hD.le₂.trans (mul_le_mul_of_nonneg_left (hD.mono₀ hji) hρ.c_nonneg)
  -- a root of the first two forms
  have hroot : r ∈ 𝓡₀ → ∀ {i : ℕ} {Ω : ℕ → Set Torus} {X' : Set Torus}, IsBelow r.P i Ω X' →
      (r.P.restrict i Ω X').IsExplicit Q (ρ.const r₀ r₁ c) .large → (r.P.restrict i Ω X').IsInterior → ∀ {j : ℕ} {X : Set Torus}, X ⊆ X' →
      j₀ ≤ j → j + D ≤ i → Formed.InSet Q ρ 𝓡 .strict ⟨r.P.restrict j Ω X, r.W, r.R.restrict j Ω X, r.WR⟩ false (r.P.restrict j Ω X)
        (r.R.restrict j Ω X) := fun hr i Ω X' hb hP hint j X hX hj hjD => by
    have hr' := h𝓡₀ r hr hb hint hX hj hjD
    have hE := hP.deep hL hρ hD hb.zero hb.anti hint hX hj hjD
    have ha : ∀ i < j, Ω (i + 1) ⊆ Ω i := fun i hi => hb.anti i (by omega)
    exact ⟨.root hr' ⟨le_rfl, hb.zero, ha, fun _ _ => subset_rfl, subset_rfl⟩, hE,
      baseCurrent_of_explicit hComplex hρ hE (h𝓡.current_eq _ hr')⟩
  induction h generalizing j X with
  | @root i Ω X' hr hb => exact ⟨⟨r.P.restrict j Ω X, r.W, r.R.restrict j Ω X, r.WR⟩, rfl, rfl, hroot hr hb hP hint hX hj hjD⟩
  | @third tw P R i Ω X' h hb =>
    have hb' : IsBelow P j Ω X := hb.trans (⟨by have : j + D ≤ i := hjD; show j ≤ i; omega, hb.zero,
      fun l hl => hb.anti l (by have : j + D ≤ i := hjD; omega), fun _ _ => subset_rfl, hX⟩ : IsBelow (P.restrict i Ω X') j Ω X)
    have hW := baseCurrent_restrict hL hρ h.formed.shape.2.1.zero h.formed.shape.2.1.anti h.base hb' P.Ub P.J
    rw [show lowerSize P.j j .large = .strict from ite_eq_left (by have := hb.scale; have : j + D ≤ i := hjD; omega)] at hW
    exact ⟨r, rfl, rfl, h.formed.restrict hb', hP.deep hL hρ hD hb.zero hb.anti hint hX hj hjD, hW⟩
  | @moved tw P R n i Ω X' A ψ' h hP' hint' hn hin hb hA ih =>
    have hjD' : j + D ≤ i := hjD
    obtain ⟨h0, ha⟩ := h.label
    -- the pair over which the move is made, for the scale `n + 1 - D`
    obtain ⟨r', hW, hWR, h'⟩ := ih hP' hint' (j := n - D + 1) subset_rfl (by omega) (by omega)
    have ha' : ∀ l < n - D + 1, P.Ω (l + 1) ⊆ P.Ω l := fun l hl => ha l (by omega)
    have hb' : IsBelow (P.restrict (n - D + 1) P.Ω P.X) j Ω X :=
      ⟨by show j ≤ n - D + 1; omega, hb.zero, fun l hl => hb.anti l (by omega), fun l hl => hb.seq l (by omega), hX.trans hb.set⟩
    have hW' := baseCurrent_restrict (P := P.restrict (n - D + 1) P.Ω P.X) hL hρ h0 ha' h'.base hb' (P.move hG j Ω X A ψ').Ub (P.move hG j Ω X A ψ').J
    rw [show lowerSize _ j .strict = .strict from ite_self _] at hW'
    exact ⟨r', hW, hWR, .moved (P := P.restrict (n - D + 1) P.Ω P.X) (R := R.restrict (n - D + 1) P.Ω P.X) h'.formed (PairData.IsExplicit.mono (P := P.restrict (n - D + 1) P.Ω P.X) hρ (.inr rfl) h0 ha' h'.explicit)
      (BaseCurrent.large (P := P.restrict (n - D + 1) P.Ω P.X) hρ h0 ha' h'.base) rfl (by omega) hb'
      (hA.restrict_scale hX (Nat.sub_le n D) (h₂ n (by omega) (by omega))), hP.deep hL hρ hD hb.zero hb.anti hint hX hj hjD, hW'⟩
  | @free i i' Ω' Ω X' X'' A J hr hb hP' hint' hb₁ hA =>
    have hjD' : j + D ≤ i' := hjD
    have hii : i' ≤ i := hb₁.scale
    have h' := hroot hr hb hP' hint' (j := i - D) subset_rfl (by omega) (by omega)
    have ha' : ∀ l < i - D, Ω' (l + 1) ⊆ Ω' l := fun l hl => hb.anti l (by omega)
    have hb' : IsBelow (r.P.restrict (i - D) Ω' X') j Ω X :=
      ⟨by show j ≤ i - D; omega, hb₁.zero, fun l hl => hb₁.anti l (by omega), fun l hl => hb₁.seq l (by omega), hX.trans hb₁.set⟩
    have hW' := baseCurrent_restrict (P := r.P.restrict (i - D) Ω' X') hL hρ hb.zero ha' h'.base hb' (MovedPlaquette.move r.P.Ub A (a0 S)) J
    rw [show lowerSize _ j .strict = .strict from ite_self _] at hW'
    refine ⟨⟨r.P.restrict (i - D) Ω' X', r.W, r.R.restrict (i - D) Ω' X', r.WR⟩, rfl, rfl, .free (i := i - D) (Ω' := Ω') (X' := X') (h𝓡₀ r hr hb hint' subset_rfl (by omega) (by omega)) ⟨le_rfl, hb.zero, ha', fun _ _ => subset_rfl, subset_rfl⟩
      (h'.explicit.mono hρ (.inr rfl) hb.zero ha') hb' (IsFreeField.restrict_scale (ρ := ρ.const r₀ r₁ c) (ρ' := ρ) hX (Nat.sub_le i D) (h₂ i (by omega) (by omega)) ?_ hA),
      hP.deep hL hρ hD hb₁.zero hb₁.anti hint hX hj hjD, hW'⟩
    have hθ := hρ.ρ₀_nonneg (i - D)
    have h3 := hD.le₀.trans (mul_le_mul_of_nonneg_left (hD.mono₀ (show j₀ ≤ i - D by omega)) (by linarith only [hρ.half_le]))
    rw [hratio i (by omega)]
    show ((S.L : ℝ) ^ D)⁻¹ * (r₀ / ρ.CJ) ≤ ρ.ρ₀ (i - D) / ρ.CJ
    rw [← mul_div_assoc, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (h3.trans (mul_le_of_le_one_left hθ hρ.lt_one.le)) (by linarith only [hρ.one_le_CJ])
  | @movedThird tw P R i Ω X' A ψ' h hint' hb hA =>
    have hjD' : j + D ≤ i := hjD
    have hiP : i ≤ P.j := hb.scale
    have hPl := h.formed.shape.2.1
    -- the pair over which the move is made, for the scale `j + 1`
    obtain ⟨P₁, R₁, h₁, h₁j, h₁b, h₁m, h₁R, h₁U⟩ : ∃ P₁ R₁ : PairData S N, Formed.InSet Q ρ 𝓡 .large r tw P₁ R₁ ∧ P₁.j = j + 1 ∧
        IsBelow P₁ j Ω X ∧ P₁.move hG j Ω X A ψ' = P.move hG j Ω X A ψ' ∧ R₁.restrict j Ω X = R.restrict j Ω X ∧ P₁.U = P.U := by
      rcases Nat.lt_or_ge (j + 1) P.j with hlt | hge
      · have h1 := h.restrict_interior hL hρ hint' hlt
        have ha : ∀ l < j + 1, P.Ω (l + 1) ⊆ P.Ω l := fun l hl => hPl.anti l (hl.trans hlt)
        exact ⟨_, _, ⟨h1.formed, PairData.IsExplicit.mono (P := P.restrict (j + 1) P.Ω P.X) hρ (.inr rfl) hPl.zero ha h1.explicit,
          BaseCurrent.large (P := P.restrict (j + 1) P.Ω P.X) hρ hPl.zero ha h1.base⟩, rfl,
          ⟨by show j ≤ j + 1; omega, hb.zero, fun l hl => hb.anti l (by omega), fun l hl => hb.seq l (by omega), hX.trans hb.set⟩, rfl, rfl, rfl⟩
      · exact ⟨P, R, h, by omega, ⟨by omega, hb.zero, fun l hl => hb.anti l (by omega), fun l hl => hb.seq l (by omega), hX.trans hb.set⟩,
          rfl, rfl, rfl⟩
    have hP₁l := h₁.formed.shape.2.1
    have hW' := baseCurrent_restrict hL hρ hP₁l.zero hP₁l.anti h₁.base h₁b (P.move hG j Ω X A ψ').Ub (P.move hG j Ω X A ψ').J
    rw [show lowerSize P₁.j j .large = .strict from ite_eq_left (by omega)] at hW'
    have hsize : sp S.L S.k j / sp S.L S.k P.j * (c * r₀) ≤ ρ.ρ₂ j := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD.c_nonneg hD.r₀_nonneg)) (h₂ (j + D) (by omega) (by omega) |>.trans_eq
        (by rw [Nat.add_sub_cancel]))
      rw [Nat.add_sub_cancel]
      exact div_le_div_of_nonneg_left (hs0 j).le (hs0 _) (sp_mono S (by omega))
    have hA' : IsMoveField Q j X P₁.U (ρ.ρ₂ j) A ψ' := by
      rw [h₁U]
      exact hA.restrict_scale hX (by omega) hsize
    have hf := Formed.moved h₁.formed h₁.explicit h₁.base h₁j le_rfl h₁b hA'
    rw [h₁m, h₁R] at hf
    have hWU : BaseCurrent hG Q ρ .strict ((P.move hG i Ω X' A ψ').restrict j Ω X) r.W := by
      have e : (P₁.move hG j Ω X A ψ').U = (P.move hG j Ω X A ψ').U := h₁U
      have h4 : (⟨j, Ω, X, (P.move hG j Ω X A ψ').Ub, (P.move hG j Ω X A ψ').J, P₁.U⟩ : PairData S N) = (P.move hG i Ω X' A ψ').restrict j Ω X := by
        rw [h₁U]; rfl
      exact h4 ▸ hW'
    exact ⟨r, rfl, rfl, hf, hP.deep hL hρ hD hb.zero hb.anti hint hX hj hjD, hWU⟩

omit [NeZero N] in
/-- **The numbers of the kind (i)** in the step on the minimisers: a weighted supremum of at most `r̄₁` at a point of a layer `m' ≥ j + D`
satisfies `L^{-(m'-i)}Σ ≤ β_i` for `i ≤ j`, with the nondecreasing numbers `β_i = L^{-(j-i)}θρ_{1,j} ≤ ρ_{1,i}`. -/
theorem deep_weight_le (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (hD : IsDeepRadii S ρ r₀ r₁ c D j₀) {j m' : ℕ} (hj : j₀ ≤ j)
    (hm : j + D ≤ m') {w : ℝ} (hw : w ≤ r₁) :
    (∀ i ≤ j, w / (S.L : ℝ) ^ (m' - i) ≤ ρ.θ * ρ.ρ₁ j / (S.L : ℝ) ^ (j - i)) ∧
      (∀ i i', i ≤ i' → i' ≤ j → ρ.θ * ρ.ρ₁ j / (S.L : ℝ) ^ (j - i) ≤ ρ.θ * ρ.ρ₁ j / (S.L : ℝ) ^ (j - i')) ∧
      ∀ i ≤ j, ρ.θ * ρ.ρ₁ j / (S.L : ℝ) ^ (j - i) ≤ ρ.ρ₁ i := by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ S.L := by linarith only [hL']
  have hθ : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hρj := hρ.ρ₁_nonneg j
  refine ⟨fun i hi => ?_, fun i i' hii hi' => ?_, fun i hi => ?_⟩
  · have h1 := hD.le₁.trans (mul_le_mul_of_nonneg_left (hD.mono₁ hj) hθ)
    calc w / (S.L : ℝ) ^ (m' - i) ≤ r₁ / (S.L : ℝ) ^ (m' - i) := div_le_div_of_nonneg_right hw (by positivity)
      _ ≤ r₁ / (S.L : ℝ) ^ (D + (j - i)) :=
        div_le_div_of_nonneg_left hD.r₁_nonneg (by positivity) (pow_le_pow_right₀ hL1 (by omega))
      _ = r₁ / (S.L : ℝ) ^ D / (S.L : ℝ) ^ (j - i) := by rw [pow_add, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
  · exact div_le_div_of_nonneg_left (mul_nonneg hθ hρj) (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  · rw [div_le_iff₀ (by positivity)]
    refine (mul_le_of_le_one_left hρj hρ.lt_one.le).trans ?_
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Nat.sub_self, pow_zero, mul_one]
    · have h1 := hρ.growth₁ i j hlt
      have h2 : (2 : ℝ) ^ (j - i) ≤ (S.L : ℝ) ^ (j - i) := pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
      have h3 := mul_le_mul_of_nonneg_right h2 (hρ.ρ₁_nonneg i)
      have h4 : 0 ≤ (2 : ℝ) ^ (j - i) * ρ.ρ₁ i := mul_nonneg (by positivity) (hρ.ρ₁_nonneg i)
      linarith only [h1, h3, h4]

/-- The constant radii themselves have the numbers of `prop:deep-membership` with the depth `1`. -/
theorem isDeepRadii_const (hL : 28 ≤ S.L) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) : IsDeepRadii S (ρ.const r₀ r₁ c) r₀ r₁ c 1 0 := by
  have hr₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have hr₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  have hθ : 1 / 2 ≤ ρ.θ := hρ.half_le
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hdiv : ∀ {t : ℝ}, 0 ≤ t → t / (S.L : ℝ) ^ 1 ≤ 1 / 2 * t := fun {t} ht => by
    rw [pow_one, div_le_iff₀ (by linarith only [hL'])]
    linarith only [mul_le_mul_of_nonneg_right hL' ht, ht]
  have hc : 0 ≤ c * r₀ := mul_nonneg hρ.c_nonneg hr₀
  exact ⟨le_rfl, hr₀, hr₁, hρ.c_nonneg, monotone_const, monotone_const, (hdiv hr₀).trans (mul_le_mul_of_nonneg_right hθ hr₀),
    (hdiv hr₁).trans (mul_le_mul_of_nonneg_right hθ hr₁), (hdiv hc).trans (show 1 / 2 * (c * r₀) ≤ c * r₀ by linarith only [hc])⟩

/-- **`prop:deep-membership` for the constant radii themselves**: the restriction to a domain of a strictly lower scale is a pair of
`𝔈°_j(X; θρ̄)`, on an interior domain. -/
theorem DeepFormed.restrict_const (hL : 28 ≤ S.L) (hρ : (ρ.const r₀ r₁ c).IsValid N S.L) (h : DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw P R)
    (hP : P.IsExplicit Q (ρ.const r₀ r₁ c) .large) (hint : P.IsInterior) {j : ℕ} {X : Set Torus} (hX : X ⊆ P.X) (hj : j < P.j) :
    DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r tw (P.restrict j P.Ω X) (R.restrict j P.Ω X) ∧
      (P.restrict j P.Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict ∧ (P.restrict j P.Ω X).IsInterior := by
  obtain ⟨h0, ha⟩ := h.label
  have hr₀ : 0 ≤ r₀ := hρ.ρ₀_nonneg 0
  have hr₁ : 0 ≤ r₁ := hρ.ρ₁_nonneg 0
  have hθ : 1 / 2 ≤ ρ.θ := hρ.half_le
  have hD := isDeepRadii_const hL hρ
  have hsub : ∀ t, j + t ≤ P.j → P.Ω (j + t) ⊆ P.Ω j := fun t => by
    induction t with
    | zero => exact fun _ => subset_rfl
    | succ t ih => exact fun ht => (ha (j + t) (by omega)).trans (ih (by omega))
  have hb : IsBelow P j P.Ω X := ⟨hj.le, h0, fun i hi => ha i (hi.trans hj), fun _ _ => subset_rfl, hX⟩
  refine ⟨?_, PairData.IsExplicit.deep (ρ := ρ.const r₀ r₁ c) hL hρ hD h0 ha hP hint hX (Nat.zero_le j) hj, fun x hx z hz => ?_⟩
  · have h1 : ∀ (i : ℕ) (t : ℝ), sp S.L S.k i / sp S.L S.k i * t ≤ t := fun i t => by
      rw [div_self (Lattices.sp_pos S.Lpos i).ne', one_mul]
    cases h with
    | root hr hb₀ => exact .root hr (hb₀.trans hb)
    | @third tw P R i Ω X' h hb₀ => exact .third (P := P) (R := R) h (hb₀.trans hb)
    | @moved tw P R n i Ω X' A ψ' h hP' hint' hn hin hb₀ hA =>
      exact .moved (R := R) h hP' hint' hn (hb.scale.trans hin) (hb₀.trans hb) (hA.restrict_scale hX le_rfl (h1 _ _))
    | free hr hb₀ hP' hint' hb₁ hA =>
      exact .free hr hb₀ hP' hint' (hb₁.trans hb) (hA.restrict_scale hX le_rfl (h1 _ _) (h1 _ _))
    | @movedThird tw P R i Ω X' A ψ' h hint' hb₀ hA => exact .movedThird (R := R) h hint' (hb₀.trans hb) (hA.restrict_scale hX le_rfl (h1 _ _))
  · have h2 := hsub (P.j - j) (by omega)
    rw [show j + (P.j - j) = P.j by omega] at h2
    exact h2 (hint x (hX hx) z (hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sp_mono S hj.le) (by positivity)) (by norm_num))))

end

end CoreLean.WilsonLoop

end
