module

public import CoreLean.LAIII33
public import CoreLean.StepActBg
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.MembershipTwist

@[expose] public section

/-!
# The formations of the pairs of the constructions

`def:evaluation-pairs` (Core, `BALABAN_CORE.tex`) with its five kinds, `lem:base-current`, and the first part of `lem:real-point`.

A pair is formed from a *root*, a pair of the kinds (i) or (ii) (a minimiser, or a configuration of a chain), by finitely many moves (iii),
free fields (iv), and twists (v). A root is given with its base and with its real point (`Root`); the class of the roots is a parameter,
because the minimisers and the chains are defined in later sections, and `IsRootClass` states what the formations use of it: the second
entry of a root is the current of its base, and its real point is a real pair of the class with the same gauge field, which satisfies the
explicit conditions with the radii of the root, for the kind (ii) with the larger radii.

The current of the base satisfies (E4) with the gauge field `U` if and only if the pair `(U, J(W))` with the field zero satisfies the explicit
conditions, the condition (E1) for `U` being one of those of the pair; `BaseCurrent` is stated in this form.

## Main results

* `Formed`, `Formed.InSet`: the formations, and the sets `𝔈_j(X; θρ)`, `𝔈_j(X; ρ)` with the requirement on the current of the base.
* `baseCurrent_of_explicit`, `baseCurrent_restrict`: `lem:base-current`(ii), (iii).
* `Formed.restrict`: the formations are closed under restriction; `Formed.InSet.move`: a step.
* `Formed.InSet.realPoint`: `lem:real-point`, the membership of the real point.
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

/-- The restriction of a pair to a set, for a lower scale and the sequence of another label. -/
def PairData.restrict (P : PairData S N) (j : ℕ) (Ω : ℕ → Set Torus) (X : Set Torus) : PairData S N := ⟨j, Ω, X, P.Ub, P.J, P.U⟩

/-- The pair with another second entry. -/
def PairData.withSecond (P : PairData S N) (J : Forms) : PairData S N := ⟨P.j, P.Ω, P.X, P.Ub, J, P.U⟩

/-- **A root of a formation**: a pair on the whole domain on which it is constructed, its base `W`, its real point, and the base of the real
point. -/
structure Root (S : SeqDom) (N : ℕ) where
  P : PairData S N
  W : Config N (SequenceAverages.N0 S)
  R : PairData S N
  WR : Config N (SequenceAverages.N0 S)

/-- The real point of a root as a root. -/
def Root.real (r : Root S N) : Root S N := ⟨r.R, r.WR, r.R, r.WR⟩

/-- **The requirement on the current of the base** `W`: `J(W) = D^*_UK₀ + D_Uψ₀ + p₀` with forms which satisfy the bounds of (E4) with the
radii of the set, stated as the explicit conditions of the pair `(U, J(W))` with the gauge field `U` and the field zero. -/
def BaseCurrent (hG : G.LieInput) (Q : PairSetting hG S) (ρ : StepRadii) (s : PairSize) (P : PairData S N) (W : Cfg) : Prop :=
  ∃ K ψ p, ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor s P.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ P.U (current (aC S) hG W) P.U 0 K ψ p

/-- The labels are nested: the domain `X` and the sequence `Ω` of a pair at scale `j` lie in those of `P`. -/
structure IsBelow (P : PairData S N) (j : ℕ) (Ω : ℕ → Set Torus) (X : Set Torus) : Prop where
  scale : j ≤ P.j
  zero : Ω 0 = Set.univ
  anti : ∀ i < j, Ω (i + 1) ⊆ Ω i
  seq : ∀ i ≤ j, Ω i ⊆ P.Ω i
  set : X ⊆ P.X

/-- **A free field** (`def:evaluation-pairs`(iv)) at scale `i` on `X`: `a_i‖𝐀‖`, `a_i²‖∇_U𝐀‖ ≤ ρ_{2,i}`, and a second entry of the size
`ρ_{0,i}/C_J` at scale `i`. -/
structure IsFreeField {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (i : ℕ) (X : Set Torus) (U : Cfg) (A J : Forms) : Prop where
  form_mem : ∀ μ x, A μ x ∈ G.lieC
  form_sup : sp S.L S.k i * sup1On S X A ≤ ρ.ρ₂ i
  form_grad : sp S.L S.k i ^ 2 * supGradOn S X U A ≤ ρ.ρ₂ i
  second : IsOfSize S hG Q.βd X U i (ρ.ρ₀ i / ρ.CJ) J

/-- **A twist** (`def:evaluation-pairs`(v)) at scale `i` on `X`: a `0`-form `λ` with values in `𝔤^c`, small with its differences in the unit
of the layer near every site (the bounds of `lem:twist-interpolation`), for which the form `𝐀` with `𝐔^s = e^{ia₀𝐀}𝐔` satisfies `a_i‖𝐀‖`,
`a_i²‖∇_U𝐀‖ ≤ ρ_{2,i}`. -/
structure IsTwist (G : GaugeGroup N) (ρ : StepRadii) (i j : ℕ) (Ω : ℕ → Set Torus) (X : Set Torus) (Ub U : Cfg)
    (l : Form0 N (SequenceAverages.N0 S)) : Prop where
  mem : ∀ x, l x ∈ G.lieC
  size : TwistSize X Ω j U l fun _ => 1 / 2048
  form_sup : sp S.L S.k i * sup1On S X (twistForm Ub l) ≤ ρ.ρ₂ i
  form_grad : sp S.L S.k i ^ 2 * supGradOn S X U (twistForm Ub l) ≤ ρ.ρ₂ i

/-- **The formations** (`def:evaluation-pairs`): `Formed Q ρ 𝓡 r tw P R` says that `P` is formed from the root `r`, that `R` is its real point,
the pair of the same formation with the fields zero, the second entry zero in (iv), and the transformations `1`; and `tw` tells whether
the last formation is a twist. The pairs of the kinds (i) and (ii) are the restrictions of the roots. The pairs over which one forms
satisfy the explicit conditions and the requirement on the current of the base with the radii `ρ`. The real point does not depend on the
fields, so that it is the same for all pairs of a family. -/
inductive Formed {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (r : Root S N) :
    Bool → PairData S N → PairData S N → Prop
  | root {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} : r ∈ 𝓡 → IsBelow r.P j Ω X →
      Formed Q ρ 𝓡 r false (r.P.restrict j Ω X) (r.R.restrict j Ω X)
  | moved {tw : Bool} {P R : PairData S N} {n j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {A : Forms}
      {ψ' : Form0 N (SequenceAverages.N0 S)} : Formed Q ρ 𝓡 r tw P R → P.IsExplicit Q ρ .large → BaseCurrent hG Q ρ .large P r.W →
      P.j = n + 1 → j ≤ n → IsBelow P j Ω X → IsMoveField Q n X P.U (ρ.ρ₂ n) A ψ' →
      Formed Q ρ 𝓡 r false (P.move hG j Ω X A ψ') (R.restrict j Ω X)
  | free {i j : ℕ} {Ω' Ω : ℕ → Set Torus} {X' X : Set Torus} {A J : Forms} : r ∈ 𝓡 → IsBelow r.P i Ω' X' →
      (r.P.restrict i Ω' X').IsExplicit Q ρ .large → IsBelow (r.P.restrict i Ω' X') j Ω X → IsFreeField Q ρ i X r.P.U A J →
      Formed Q ρ 𝓡 r false ⟨j, Ω, X, MovedPlaquette.move r.P.Ub A (a0 S), J, r.P.U⟩ ((r.R.restrict j Ω X).withSecond 0)
  | twisted {P R : PairData S N} {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {l : Form0 N (SequenceAverages.N0 S)} :
      Formed Q ρ 𝓡 r false P R → P.IsExplicit Q ρ .large → BaseCurrent hG Q ρ .large P r.W → IsBelow P j Ω X →
      IsTwist G ρ P.j j Ω X P.Ub P.U l →
      Formed Q ρ 𝓡 r true ⟨j, Ω, X, P.Ub.gauge (twistGauge l), fun μ x => Ad (twistGauge l x) (P.J μ x), P.U⟩ (R.restrict j Ω X)

/-- **The sets `𝔈_j(X; θρ)` and `𝔈_j(X; ρ)`**: the formed pairs which satisfy the explicit conditions with the radii of the set, the current
of whose base satisfies (E4) with these radii. The Core makes this requirement for the kinds (iv) and (v) only; for the others it holds
(`baseCurrent_of_explicit`, `baseCurrent_restrict`). -/
structure Formed.InSet {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (s : PairSize) (r : Root S N) (tw : Bool)
    (P R : PairData S N) : Prop where
  formed : Formed Q ρ 𝓡 r tw P R
  explicit : P.IsExplicit Q ρ s
  base : BaseCurrent hG Q ρ s P r.W

/-- **What the formations use of the roots.** The set `𝓒` contains the roots of the kind (ii), the configurations of the chains, on their
domains at the scale of the order of the chain. The real point of a minimiser satisfies the conditions wherever a pair with its gauge field
does (`lem:layer-gauge-condition` for (E4), the others being conditions on the gauge field); the real point of a chain satisfies them with
the larger radii on its domain (`prop:chain-membership`(iii)). -/
structure IsRootClass {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 𝓒 : Set (Root S N)) : Prop where
  zero : ∀ r ∈ 𝓡, r.P.Ω 0 = Set.univ
  anti : ∀ r ∈ 𝓡, ∀ i < r.P.j, r.P.Ω (i + 1) ⊆ r.P.Ω i
  current_eq : ∀ r ∈ 𝓡, ∀ μ x, IsInteriorBond S (fineSet S r.P.X) μ x → r.P.J μ x = current (aC S) hG r.W μ x
  real_pair : ∀ r ∈ 𝓡, r.R.j = r.P.j ∧ r.R.Ω = r.P.Ω ∧ r.R.X = r.P.X ∧ r.R.U = r.P.U
  real_mem : ∀ r ∈ 𝓡, ∀ μ x, r.R.Ub μ x ∈ G.carrier ∧ r.R.J μ x ∈ G.lie
  real_root : ∀ r ∈ 𝓡, r.real ∈ 𝓡
  minimiser : ∀ r ∈ 𝓡, r ∉ 𝓒 → ∀ s j Ω X, IsBelow r.P j Ω X → (∃ Ub J, (⟨j, Ω, X, Ub, J, r.P.U⟩ : PairData S N).IsExplicit Q ρ s) →
    (r.R.restrict j Ω X).IsExplicit Q ρ s
  chain : ∀ r ∈ 𝓒, r ∈ 𝓡 → r.R.IsExplicit Q ρ .large

/-! ### The current of the base -/

section Base

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}

/-- **The pair of a gauge field with its own second entry**: the conditions of a pair with the second entry `J` give those of the pair
`(U, J')`, with the field zero, if `J' = J` at the interior bonds. -/
theorem ExplicitConditions.of_gauge (hComplex : G.carrier ≤ G.complexified) {βd : ℝ} {Ω : ℕ → Set Torus} {j : ℕ} {X : Set Torus}
    {d ρ₀ ρ₁ : ℕ → ℝ} (hd : ∀ i ≤ j, 0 ≤ d i * ρ₁ i) {CJ : ℝ} {Ub : Cfg} {J J' : Forms} {U : Cfg} {A' : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J' μ x = J μ x) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ U J' U 0 K ψ p :=
  { hq with
    rep := fun μ x _ => by
      rw [Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul]
    pair_mem := fun μ x => hComplex (hq.real_mem μ x)
    form_mem := fun μ x _ => G.lie_subset_lieC G.zero_mem_lie
    plaq_pair := hq.plaq_real
    form_sup := fun i x hx μ _ => by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hd i hx.le
    form_grad := fun i x hx μ ν _ => by
      rw [show Transports.gradU (aC S) U (0 : Forms) (μ, ν) x = 0 by simp [Transports.gradU, Dfw, Ad], norm_zero, mul_zero]
      exact hd i hx.le
    second := fun μ x hI => (hJ μ x hI).trans (hq.second μ x hI) }

/-- **The second entry zero.** -/
theorem ExplicitConditions.zero_second {βd : ℝ} {Ω : ℕ → Set Torus} {j : ℕ} {X : Set Torus} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ}
    (hd : ∀ i ≤ j, 0 ≤ d i * (ρ₀ i / CJ)) {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms} (hq : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub 0 U A' 0 0 0 := by
  have hz := G.lie_subset_lieC G.zero_mem_lie
  have hA : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  exact
    { hq with
      K_mem := fun _ _ _ _ _ => hz
      ψ_mem := fun _ _ => hz
      p_mem := fun _ _ _ => hz
      K_skew := fun _ _ _ _ _ => neg_zero.symm
      second := fun μ x _ => by simp [Ds2, D0, Dfw, Dbw, hA]
      K_sup := fun i x hx μ ν _ _ => by simpa using hd i hx.le
      K_holder := fun i x hx μ ν x' γ _ _ _ _ _ => by simpa [hA] using hd i hx.le
      ψ_sup := fun i x hx _ => by simpa using hd i hx.le
      ψ_holder := fun i x hx x' γ _ _ _ _ => by simpa [hA] using hd i hx.le
      p_sup := fun i x hx μ _ => by simpa using hd i hx.le }

lemma StepRadii.IsValid.factor_mul_nonneg (hρ : ρ.IsValid N S.L) (s : PairSize) {l j : ℕ} (hlj : l ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ρ.factor s j l * t := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hρ.factor_mem s hlj).1) ht

/-- **`lem:base-current`(ii) for the roots**: a pair whose second entry is the current of its base. -/
theorem baseCurrent_of_explicit (hComplex : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {s : PairSize} {P : PairData S N} {W : Cfg}
    (hP : P.IsExplicit Q ρ s) (hW : ∀ μ x, IsInteriorBond S (fineSet S P.X) μ x → P.J μ x = current (aC S) hG W μ x) :
    BaseCurrent hG Q ρ s P W := by
  obtain ⟨-, A', K, ψ, p, hq⟩ := hP
  exact ⟨K, ψ, p, hq.of_gauge hComplex (fun i hi => hρ.factor_mul_nonneg s hi (hρ.ρ₁_nonneg i)) fun μ x hI => (hW μ x hI).symm⟩

/-- **`lem:base-current`(ii), (iii)**: the current of the base of a pair satisfies the requirement at every pair which is formed over it, with
the radii `θρ` if the scale is strictly lower, and with the radii of the hypothesis if the scale is the same. -/
theorem baseCurrent_restrict (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {s : PairSize} {P : PairData S N} {W : Cfg} (h0 : P.Ω 0 = Set.univ)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hP : BaseCurrent hG Q ρ s P W) {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} (hb : IsBelow P j Ω X)
    (Ub : Cfg) (J : Forms) : BaseCurrent hG Q ρ (lowerSize P.j j s) ⟨j, Ω, X, Ub, J, P.U⟩ W := by
  obtain ⟨K, ψ, p, hq⟩ := hP
  exact ⟨K, ψ, p, hq.restrict_scale hL Q.βd_pos.le hρ hb.scale h0 hanti hb.seq hb.set⟩

end Base

/-! ### The formations and restrictions -/

section Formed

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 𝓒 : Set (Root S N)} {r : Root S N} {tw : Bool} {P R : PairData S N}

/-- A quantity with `k ≥ 1` powers of the unit, in the unit of a lower scale and for a smaller set. -/
theorem unit_lower {i' i : ℕ} (h : i' ≤ i) {k : ℕ} (hk : 1 ≤ k) {T' T : ℝ} (hT : 0 ≤ T) (hTT : T' ≤ T) :
    sp S.L S.k i' ^ k * T' ≤ sp S.L S.k i' / sp S.L S.k i * (sp S.L S.k i ^ k * T) := by
  have h1 := Lattices.sp_pos (k := S.k) S.Lpos i'
  have h2 := Lattices.sp_pos (k := S.k) S.Lpos i
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have e : sp S.L S.k i' / sp S.L S.k i * (sp S.L S.k i ^ (t + 1) * T) = sp S.L S.k i' * sp S.L S.k i ^ t * T := by
    rw [pow_succ]; field_simp
  rw [e, pow_succ']
  exact (mul_le_mul_of_nonneg_left hTT (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le (sp_mono S h) t) h1.le) hT)

/-- The form zero is of every size. -/
theorem isOfSize_zero (hG : G.LieInput) (βd : ℝ) (X : Set Torus) (U : Cfg) (i : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : IsOfSize S hG βd X U i γ 0 := by
  have hz := G.lie_subset_lieC G.zero_mem_lie
  have hA : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  have hgo : ∀ {T : ℝ} (k : ℕ), T ≤ 0 → sp S.L S.k i ^ k * T ≤ γ := fun k hT =>
    (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Lattices.sp_pos S.Lpos i).le k) hT).trans hγ
  exact ⟨hγ, 0, 0, 0,
    { K_mem := fun _ _ _ _ _ => hz
      ψ_mem := fun _ _ => hz
      p_mem := fun _ _ _ => hz
      eq := fun μ x _ => by simp [Ds2, D0, Dfw, Dbw, hA]
      K_sup := hgo 2 ((supOn_le_iff le_rfl).2 fun _ _ => by simp)
      K_holder := hgo 2 ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [hA])
      ψ_sup := hgo 2 ((supOn_le_iff le_rfl).2 fun _ _ => by simp)
      ψ_holder := hgo 2 ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [hA])
      p_sup := hgo 3 ((supOn_le_iff le_rfl).2 fun _ _ => by simp)
      K_skew := fun _ _ _ _ _ => neg_zero.symm }⟩

/-- **The size of a divergence form** on a smaller set and for a lower scale. -/
theorem IsOfSize.restrict_scale {βd : ℝ} (hβ : 0 ≤ βd) {X' X : Set Torus} (hX : X' ⊆ X) {U : Cfg} {i' i : ℕ} (hi : i' ≤ i) {γ γ' : ℝ}
    (hγ : sp S.L S.k i' / sp S.L S.k i * γ ≤ γ') {J : Forms} (h : IsOfSize S hG βd X U i γ J) : IsOfSize S hG βd X' U i' γ' J := by
  have h1 := Lattices.sp_pos (k := S.k) S.Lpos i'
  have h2 := Lattices.sp_pos (k := S.k) S.Lpos i
  have hq := (div_pos h1 h2).le
  obtain ⟨h0, K, ψ, p, h⟩ := h
  have hfin : fineSet S X' ⊆ fineSet S X := preimage_mono hX
  have hpl : ∀ {μ ν x}, PlaqIn (fineSet S X') μ ν x → PlaqIn (fineSet S X) μ ν x := fun h =>
    ⟨hfin h.1, hfin h.2.1, hfin h.2.2.1, hfin h.2.2.2⟩
  have hin : ∀ {μ x}, IsInteriorBond S (fineSet S X') μ x → IsInteriorBond S (fineSet S X) μ x := fun h =>
    ⟨⟨hfin h.1.1, hfin h.1.2⟩, fun ν hν => ⟨hpl (h.2 ν hν).1, hpl (h.2 ν hν).2⟩⟩
  have hgo : ∀ {k : ℕ}, 1 ≤ k → ∀ {T' T : ℝ}, 0 ≤ T → T' ≤ T → sp S.L S.k i ^ k * T ≤ γ → sp S.L S.k i' ^ k * T' ≤ γ' :=
    fun hk _ _ hT hTT hb => (unit_lower hi hk hT hTT).trans ((mul_le_mul_of_nonneg_left hb hq).trans hγ)
  have hpw : S.L ^ i' ≤ S.L ^ i := Nat.pow_le_pow_right S.Lpos hi
  refine ⟨(mul_nonneg hq h0).trans hγ, K, ψ, p,
    { K_mem := fun μ ν x hne hP => h.K_mem μ ν x hne (hpl hP)
      ψ_mem := fun x hx => h.ψ_mem x (hfin hx)
      p_mem := fun μ x hI => h.p_mem μ x (hin hI)
      eq := fun μ x hI => h.eq μ x (hin hI)
      K_sup := hgo (by norm_num) (supOn_nonneg fun _ => norm_nonneg _) (supOn_mono (fun _ => norm_nonneg _) fun _ ha => ⟨ha.1, hpl ha.2⟩) h.K_sup
      K_holder := hgo (by norm_num) holderNormOn_nonneg
        (holderNormOn_mono S.Lpos hi hβ fun _ _ _ _ hb _ _ _ => ⟨⟨hb.1, hb.2.trans hX⟩, rfl⟩) h.K_holder
      ψ_sup := hgo (by norm_num) (supOn_nonneg fun _ => norm_nonneg _) (supOn_mono (fun _ => norm_nonneg _) fun _ ha => hfin ha) h.ψ_sup
      ψ_holder := hgo (by norm_num) holderNormOn_nonneg (holderNormOn_mono S.Lpos hi hβ fun _ _ _ _ hb _ _ _ => ⟨hb.trans hX, rfl⟩) h.ψ_holder
      p_sup := hgo (by norm_num) (supOn_nonneg fun _ => norm_nonneg _) (supOn_mono (fun _ => norm_nonneg _) fun _ ha => hin ha) h.p_sup
      K_skew := fun μ ν x hne hP => h.K_skew μ ν x hne (hpl hP) }⟩

/-- **The field of a move** on a smaller set and for a lower scale. -/
theorem IsMoveField.restrict_scale {X' X : Set Torus} (hX : X' ⊆ X) {U : Cfg} {i' i : ℕ} (hi : i' ≤ i) {h h' : ℝ}
    (hh : sp S.L S.k i' / sp S.L S.k i * h ≤ h') {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q i X U h A ψ') :
    IsMoveField Q i' X' U h' A ψ' := by
  have hβ := Q.βd_pos.le
  have hq := (div_pos (Lattices.sp_pos (k := S.k) S.Lpos i') (Lattices.sp_pos (k := S.k) S.Lpos i)).le
  have hgo : ∀ {k : ℕ}, 1 ≤ k → ∀ {T' T : ℝ}, 0 ≤ T → T' ≤ T → sp S.L S.k i ^ k * T ≤ h → sp S.L S.k i' ^ k * T' ≤ h' :=
    fun hk _ _ hT hTT hb => (unit_lower hi hk hT hTT).trans ((mul_le_mul_of_nonneg_left hb hq).trans hh)
  have hF := (hA.form.scale hi hβ)
  exact ⟨hA.form_mem, hA.fun_mem, WilsonLoop.FieldBounds.restrict_set hX hβ ⟨hF.sup.trans hh, hF.grad.trans hh, hF.holder.trans hh⟩,
    hgo (by norm_num) (supOn_nonneg fun _ => norm_nonneg _) (supOn_mono (fun _ => norm_nonneg _) fun _ ha => hX ha) hA.fun_sup,
    hgo (by norm_num) holderNormOn_nonneg (holderNormOn_mono S.Lpos hi hβ fun _ _ _ _ hb _ _ _ => ⟨hb.trans hX, rfl⟩) hA.fun_holder⟩

/-- **A free field** on a smaller set and for a lower scale. -/
theorem IsFreeField.restrict_scale {ρ' : StepRadii} {X' X : Set Torus} (hX : X' ⊆ X) {U : Cfg} {i' i : ℕ} (hi : i' ≤ i)
    (h₂ : sp S.L S.k i' / sp S.L S.k i * ρ.ρ₂ i ≤ ρ'.ρ₂ i') (h₀ : sp S.L S.k i' / sp S.L S.k i * (ρ.ρ₀ i / ρ.CJ) ≤ ρ'.ρ₀ i' / ρ'.CJ)
    {A J : Forms} (hA : IsFreeField Q ρ i X U A J) : IsFreeField Q ρ' i' X' U A J := by
  have hq := (div_pos (Lattices.sp_pos (k := S.k) S.Lpos i') (Lattices.sp_pos (k := S.k) S.Lpos i)).le
  have h1 := unit_lower (S := S) hi le_rfl (supOn_nonneg fun _ => norm_nonneg _) (sup1On_restrict S hX (A := A) (A' := A) fun _ _ _ => rfl)
  rw [pow_one, pow_one] at h1
  exact ⟨hA.form_mem, h1.trans ((mul_le_mul_of_nonneg_left hA.form_sup hq).trans h₂),
    (unit_lower hi (by norm_num) (supOn_nonneg fun _ => norm_nonneg _) (supGradOn_restrict S hX (fun _ _ _ => rfl) fun _ _ _ => rfl)).trans
      ((mul_le_mul_of_nonneg_left hA.form_grad hq).trans h₂), WilsonLoop.IsOfSize.restrict_scale Q.βd_pos.le hX hi h₀ hA.second⟩

omit [NeZero N] in
theorem IsBelow.trans {P' : PairData S N} {j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {j' : ℕ} {Ω' : ℕ → Set Torus} {X' : Set Torus}
    (h : IsBelow P j Ω X) (h' : IsBelow P' j' Ω' X') (hj : P'.j = j := by rfl) (hΩ : P'.Ω = Ω := by rfl) (hX : P'.X = X := by rfl) :
    IsBelow P j' Ω' X' := by
  subst hj hΩ hX
  exact
  ⟨h'.scale.trans h.scale, h'.zero, h'.anti, fun i hi => (h'.seq i hi).trans (h.seq i (hi.trans h'.scale)), h'.set.trans h.set⟩

/-- **The shape of a formed pair and of its real point**: the label is nested in that of the root, the gauge field is that of the root, and the
real point is the restriction of the real point of the root, with its second entry or with the second entry zero. -/
theorem Formed.shape (h : Formed Q ρ 𝓡 r tw P R) : r ∈ 𝓡 ∧ IsBelow r.P P.j P.Ω P.X ∧ P.U = r.P.U ∧
    (R = r.R.restrict P.j P.Ω P.X ∨ R = (r.R.restrict P.j P.Ω P.X).withSecond 0) := by
  induction h with
  | root hr hb => exact ⟨hr, hb, rfl, .inl rfl⟩
  | moved _ _ _ _ _ hb _ ih | twisted _ _ _ hb _ ih =>
    obtain ⟨hr, hb', hU, hR⟩ := ih
    exact ⟨hr, hb'.trans hb, hU, hR.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl⟩
  | free hr hb _ hb' _ => exact ⟨hr, hb.trans hb', rfl, .inr rfl⟩

/-- **The formations are closed under restriction** to a smaller domain for a lower scale. -/
theorem Formed.restrict (h : Formed Q ρ 𝓡 r tw P R) {j' : ℕ} {Ω' : ℕ → Set Torus} {X' : Set Torus} (hb' : IsBelow P j' Ω' X') :
    Formed Q ρ 𝓡 r tw (P.restrict j' Ω' X') (R.restrict j' Ω' X') := by
  have h1 : ∀ (i : ℕ) (t : ℝ), sp S.L S.k i / sp S.L S.k i * t ≤ t := fun i t => by
    rw [div_self (Lattices.sp_pos S.Lpos i).ne', one_mul]
  have hs0 := fun i => (Lattices.sp_pos (k := S.k) S.Lpos i).le
  induction h with
  | root hr hb => exact .root hr (hb.trans hb')
  | @moved tw P R n j Ω X A ψ' h hP hW hn hj hb hA _ =>
    exact .moved (R := R) h hP hW hn (hb'.scale.trans hj) (hb.trans hb') (hA.restrict_scale hb'.set le_rfl (h1 _ _))
  | free hr hb hP hb₁ hA => exact .free hr hb hP (hb₁.trans hb') (hA.restrict_scale hb'.set le_rfl (h1 _ _) (h1 _ _))
  | @twisted P R j Ω X l h hP hW hb hl _ =>
    refine .twisted (R := R) h hP hW (hb.trans hb') ⟨hl.mem, fun i x hx z hz hd => ?_, ?_, ?_⟩
    · obtain ⟨m, hm, -⟩ := exists_inLayer hb.zero j x
      have hsp := sp_mono S (inLayer_le hb'.scale hb.anti hb'.seq hx hm)
      obtain ⟨h1, h2, h3⟩ := hl.size m x hm z (hb'.set hz) (hd.trans hsp)
      exact ⟨h1, fun ν hν => (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans (h2 ν ⟨hb'.set hν.1, hb'.set hν.2⟩), fun μ ν hP =>
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs0 i) hsp 2) (norm_nonneg _)).trans
          (h3 μ ν ⟨hb'.set hP.1, hb'.set hP.2.1, hb'.set hP.2.2.1, hb'.set hP.2.2.2⟩)⟩
    · exact (mul_le_mul_of_nonneg_left (sup1On_restrict S hb'.set fun _ _ _ => rfl) (hs0 _)).trans hl.form_sup
    · exact (mul_le_mul_of_nonneg_left (supGradOn_restrict S hb'.set (fun _ _ _ => rfl) fun _ _ _ => rfl) (pow_nonneg (hs0 _) 2)).trans
        hl.form_grad

/-- A formed pair is a pair of the sets `EvalPair` with the formed pairs as the class of roots. -/
theorem Formed.InSet.evalPair {s : PairSize} (h : Formed.InSet Q ρ 𝓡 s r tw P R) :
    EvalPair Q ρ {P | ∃ r tw R, Formed Q ρ 𝓡 r tw P R} s P := ⟨.root ⟨r, tw, R, h.formed⟩, h.explicit⟩

/-- **`lem:step-pairs`(i) for the formations**: the moved pair over a pair of `𝔈_{n+1}(Y; ρ)` is a pair of `𝔈_j(X; θρ)`. -/
theorem Formed.InSet.move (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : ρ.IsValid N S.L)
    (hP : Formed.InSet Q ρ 𝓡 .large r tw P R) (hsep : P.IsSeparated) {n j : ℕ} (hn : n + 1 ≤ S.k) (hPj : P.j = n + 1) (hjn : j ≤ n)
    {Ω : ℕ → Set Torus} {X : Set Torus} (hb : IsBelow P j Ω X) (hE2 : LayerGauges S G Q.Br Ω j X (fun i => ρ.θ * ρ.ρ₀ i) P.U) {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q n X P.U (ρ.ρ₂ n) A ψ') :
    Formed.InSet Q ρ 𝓡 .strict r false (P.move hG j Ω X A ψ') (R.restrict j Ω X) where
  formed := .moved hP.formed hP.explicit hP.base hPj hjn hb hA
  explicit := (evalPair_move hComplex Q hL hM hρ hP.evalPair hsep hn hPj hjn hb.zero hb.seq hb.set hE2 hA).explicit
  base := by
    have h := baseCurrent_restrict hL hρ hsep.zero hP.formed.shape.2.1.anti hP.base hb (P.move hG j Ω X A ψ').Ub (P.move hG j Ω X A ψ').J
    rwa [show lowerSize P.j j .large = .strict from ite_eq_left (by omega)] at h

/-! ### The real point -/

/-- The conditions with the radii `θρ` imply those with the radii `ρ`. -/
theorem PairData.IsExplicit.mono (hρ : ρ.IsValid N S.L) {s s' : PairSize} (hs : s = s' ∨ s' = .large) (h0 : P.Ω 0 = Set.univ)
    (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (h : P.IsExplicit Q ρ s) : P.IsExplicit Q ρ s' := by
  rcases hs with rfl | rfl
  · exact h
  obtain ⟨hE, A', K, ψ, p, hq⟩ := h
  have ha := a0_pos S
  have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
  have hg : ρ.gaugeFactor s ≤ 1 := by cases s with | strict => exact hρ.lt_one.le | large => exact le_rfl
  have hE' : ∀ (B : CoverBox) (i : ℕ), B.side * a0 S / sp S.L S.k i * Q.Br * (ρ.gaugeFactor s * ρ.ρ₀ i) ≤
      B.side * a0 S / sp S.L S.k i * Q.Br * (ρ.gaugeFactor .large * ρ.ρ₀ i) := fun B i => by
    have := Lattices.sp_pos (k := S.k) S.Lpos i
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (hρ.ρ₀_nonneg i)) (by positivity)
  exact ⟨⟨fun i hi B hB => (hE.box_class i hi B hB).mono_const (hE' B i), fun B hB hB' => (hE.box_top B hB hB').mono_const (hE' B P.j)⟩, A', K, ψ, p,
    hq.mono Q.βd_pos.le h0 hanti (fun i _ => hρ.le_large s P.j i) hρ.ρ₀_nonneg hρ.ρ₁_nonneg (by linarith only [hρ.one_le_CJ])⟩

/-- **`lem:real-point`, the membership**: the real point of a pair of the set of size `s` is a real pair of the set of size `s'`, with the
gauge field and the label of the pair. Here `s'` is `ρ`, or it is `s`, provided that no chain is formed at the scale of the pair itself. -/
theorem Formed.InSet.realPoint (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (h𝓡 : IsRootClass Q ρ 𝓡 𝓒)
    {s s' : PairSize} (h : Formed.InSet Q ρ 𝓡 s r tw P R) (hs : s = s' ∨ s' = .large) (hs' : r ∈ 𝓒 → P.j = r.P.j → s' = .large) :
    Formed.InSet Q ρ 𝓡 s' r.real false R R ∧ (∀ μ x, R.Ub μ x ∈ G.carrier ∧ R.J μ x ∈ G.lie) ∧
      R.U = P.U ∧ R.j = P.j ∧ R.Ω = P.Ω ∧ R.X = P.X := by
  obtain ⟨hr, hb, hU, hR⟩ := h.formed.shape
  obtain ⟨ej, eΩ, eX, eU⟩ := h𝓡.real_pair r hr
  have hCJ : 0 < ρ.CJ := by linarith only [hρ.one_le_CJ]
  have hP : P.IsExplicit Q ρ s' := h.explicit.mono hρ hs hb.zero hb.anti
  have hb' : IsBelow r.R P.j P.Ω P.X := ⟨hb.scale.trans_eq ej.symm, hb.zero, hb.anti, by rw [eΩ]; exact hb.seq, by rw [eX]; exact hb.set⟩
  -- the restriction of the real point of the root
  have hT : (r.R.restrict P.j P.Ω P.X).IsExplicit Q ρ s' := by
    by_cases hC : r ∈ 𝓒
    · obtain ⟨-, A', K, ψ, p, hq⟩ := h𝓡.chain r hC hr
      rw [ej, eΩ, eX] at hq
      have h1 := hq.restrict_scale hL Q.βd_pos.le hρ hb.scale (h𝓡.zero r hr) (h𝓡.anti r hr) hb.seq hb.set
      refine ⟨?_, A', K, ψ, p, h1.mono Q.βd_pos.le hb.zero hb.anti (fun i _ => ?_) hρ.ρ₀_nonneg hρ.ρ₁_nonneg hCJ.le⟩
      · show LayerGauges S G Q.Br P.Ω P.j P.X _ r.R.U
        rw [eU, ← hU]
        exact hP.1
      · unfold lowerSize
        split_ifs with hlt
        · exact hρ.strict_le s' P.j i
        · exact (congrArg (fun t => ρ.factor t P.j i) (hs' hC (hb.scale.antisymm (not_lt.1 hlt)))).ge
    · exact h𝓡.minimiser r hr hC s' P.j P.Ω P.X hb ⟨P.Ub, P.J, by rw [← hU]; exact hP⟩
  have hW : BaseCurrent hG Q ρ s' (r.R.restrict P.j P.Ω P.X) r.WR :=
    baseCurrent_of_explicit hComplex hρ hT fun μ x hI => h𝓡.current_eq _ (h𝓡.real_root r hr) μ x (by
      have hfin : fineSet S P.X ⊆ fineSet S r.R.X := preimage_mono hb'.set
      exact ⟨⟨hfin hI.1.1, hfin hI.1.2⟩, fun ν hν => ⟨⟨hfin (hI.2 ν hν).1.1, hfin (hI.2 ν hν).1.2.1, hfin (hI.2 ν hν).1.2.2.1,
        hfin (hI.2 ν hν).1.2.2.2⟩, hfin (hI.2 ν hν).2.1, hfin (hI.2 ν hν).2.2.1, hfin (hI.2 ν hν).2.2.2.1, hfin (hI.2 ν hν).2.2.2.2⟩⟩)
  rcases hR with rfl | rfl
  · exact ⟨⟨.root (h𝓡.real_root r hr) hb', hT, hW⟩, h𝓡.real_mem r hr, eU.trans hU.symm, rfl, rfl, rfl⟩
  · refine ⟨⟨?_, ?_, hW⟩, fun μ x => ⟨(h𝓡.real_mem r hr μ x).1, G.zero_mem_lie⟩, eU.trans hU.symm, rfl, rfl, rfl⟩
    · have hfr : IsFreeField Q ρ P.j P.X r.R.U 0 0 := by
        have h₂ : 0 ≤ ρ.ρ₂ P.j := mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg _)
        have h₀ : 0 ≤ ρ.ρ₀ P.j / ρ.CJ := div_nonneg (hρ.ρ₀_nonneg _) hCJ.le
        have hF := fieldBounds_zero S P.X P.j r.R.U Q.βd h₂
        exact ⟨fun _ _ => G.lie_subset_lieC G.zero_mem_lie, hF.sup, hF.grad, isOfSize_zero hG Q.βd _ _ _ h₀⟩
      have h1 := Formed.free (h𝓡.real_root r hr) hb' (hT.mono hρ (.inr rfl) hb.zero hb.anti)
        (⟨le_rfl, hb.zero, hb.anti, fun _ _ => subset_rfl, subset_rfl⟩ : IsBelow (r.real.P.restrict P.j P.Ω P.X) P.j P.Ω P.X) hfr
      have e : MovedPlaquette.move r.R.Ub (0 : Forms) (a0 S) = r.R.Ub := by
        funext μ x
        rw [MovedPlaquette.move, Pi.zero_apply, Pi.zero_apply, smul_zero, smul_zero, expU_zero, one_mul]
      rw [show r.real.P.Ub = r.R.Ub from rfl, e] at h1
      exact h1
    · obtain ⟨hE, A', K, ψ, p, hq⟩ := hT
      exact ⟨hE, A', 0, 0, 0, hq.zero_second fun i hi => hρ.factor_mul_nonneg s' hi (div_nonneg (hρ.ρ₀_nonneg i) hCJ.le)⟩

end Formed

end CoreLean.WilsonLoop

end
