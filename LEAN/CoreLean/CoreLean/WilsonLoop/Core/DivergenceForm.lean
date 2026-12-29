module

public import CoreLean.WilsonLoop.Core.Locality

/-!
# Second entries on a domain — local Hölder norms and the divergence form on a set of sites

The second entry `𝐉` of a pair of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is bounded
in *divergence form*: `𝐉 = D^*_U K + D_U ψ + p` with forms `K`, `ψ`, `p` whose suprema and Hölder
moduli at the scale `j` are small (Core, `def:regular-pairs`(iv), `eq:divergence-form`).  On a
domain `X` the equation is asked at the interior bonds of `X` only, and the norms are formed with
the values of the forms in `X` (Core, `def:local-divergence-form`).  This file formalises the
latter notion on an arbitrary set `X` of fine sites, with its local Hölder seminorm.

## Main definitions

* `CoreLean.WilsonLoop.HolderBoundOn U X T s cell f c β`: the bound `c` of the Hölder seminorm
  `‖f‖^{(j)}_{β,X}` (Core, `eq:holder`, `def:local-divergence-form`) at the scale `s = a_j/a₀`, with
  the transports of `U`, over the pairs of sites of `X` with their first site in `T` and their box
  of cells in `X`.
* `CoreLean.WilsonLoop.SecondEntryForms`: a triple `(K, ψ, p)` of a `2`-form, a `0`-form and a
  `1`-form; `SecondEntryForms.IsFormOf`: `𝐉 = D^*_U K + D_U ψ + p` at the interior bonds of `X`,
  the forms having values in `𝔤^c` and `K` being antisymmetric; `SecondEntryForms.IsOfSizeOn`:
  the five numbers `eq:local-divergence-size`, with the suprema restricted to the sites of a set
  `T` and the pairs of the Hölder seminorms to those with their first site in `T`, are at most
  `γ`; `SecondEntryForms.ofP p`: the forms `(0, 0, p)`, with `isFormOf_ofP` and `isOfSizeOn_ofP`.
* `CoreLean.WilsonLoop.HasDivergenceSize G S U X j β γ J`: `𝐉` is of the size `γ` at the scale `j`
  on `X` with respect to `U` (Core, `def:local-divergence-form`).
* `CoreLean.WilsonLoop.Form1.ofBondsIn X J`: a `1`-form on the bonds of `X`, continued by `0`.

## Main statements

* `CoreLean.WilsonLoop.HolderBoundOn.congr`: the Hölder seminorm on `X` reads the configuration on
  the bonds of `X` only, the shortest paths of its pairs running in `X`
  (`CoreLean.Transports.IsShortest.mem_of_forall_boxHull`, `Core/Locality.lean`).
* `CoreLean.WilsonLoop.holderBoundOn_univ_iff`: on the whole torus the seminorm is upstream's
  `CoreLean.Transports.HolderAt`.
* The four properties stated after `def:local-divergence-form`, the first three here:
  `HasDivergenceSize.of_norm_le` (a small form is of the size `γ` with `K = 0`, `ψ = 0`),
  `HasDivergenceSize.restrict` (restriction to a smaller set), `HasDivergenceSize.of_scale_le` (a
  form of the size `γ` at the scale `j` is of the size `(a_i/a_j)² γ` at every scale `i ≤ j`);
  `HasDivergenceSize.congr` (only the configuration on the bonds of `X` enters) and
  `HasDivergenceSize.mono`.

## Implementation notes

* The forms are forms on the torus (upstream's `CoreLean.Form0`, `Form1`, `Form2`) and the
  configuration is a configuration on the torus; the conditions read them at the cells in `X`
  only (`HasDivergenceSize.congr`), so that the existence of such forms is the existence of forms
  on `X`.  A component `K_{μν}(x)` has the cell `p_{μν}(x)`, `ψ(x)` the site `x`, the component
  `(∇_U A)_{μν}(x)` the corners of `p_{μν}(x)`; a supremum restricted to a set `T` is taken over
  the components based at the sites of `T` (Core, `def:norms`(i)).
* **The pairs of sites of the Hölder seminorm.**  The Core takes the pairs `x ≠ x'` of the torus
  with `|x - x'|₁ ≤ a_j` "for which the smallest rectangular box that contains the cells of
  `f_ι(x)` and of `f_ι(x')` lies in `X`".  The box is taken here in the covering space `ℤ⁴`, about
  the representative `x + δ` of `x'` with the displacement `δ = displacement x x'`, and its image
  must lie in `X`.  For `2 a_j` less than the side of the torus this is the box of the torus (and
  for the Scales of the Core, `4 a_j < ℓ_𝕋` always, `Scales.four_mul_pow_lt_size`).
* The scale enters through `s = a_j / a₀ = L^j` (in fine units) and the bound `c = γ / a_j²` of the
  seminorm, as in upstream's `CoreLean.Transports.HolderAt`.
-/

@[expose] public section

open Finset Matrix

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Blocks Transports LatticePaths

variable [NeZero n]

/-! ### The local Hölder seminorm -/

/-- **The Hölder bound on `X`** (Core, `def:local-divergence-form`, the seminorm
`‖f‖^{(j)}_{β,X}` of `eq:holder`, with the first sites of the pairs in `T`): for every component
`f i`
with the cell `cell i` (offsets from its base site), every pair of sites `x, x'` of `X` whose
first site `x` lies in `T` (Core, `def:evaluation-pairs`(E4): "a pair of sites `(x, x')` of `X`
is counted in `X_i` if its first site `x` lies in `X_i`"), with `0 < |x - x'|₁ ≤ s`, whose box
of cells (the box hull of `cell i ∪ (δ + cell i)`, `δ` the
displacement) lies in `X`, and every shortest path `γ` from `x` to `x'`,
`‖Ad_{U(γ)} f_i(x') - f_i(x)‖ ≤ c (|x - x'|₁ / s)^β`.  The scale is `s = a_j / a₀`, and `c` bounds
the seminorm: `a_j² ‖f‖^{(j)}_{β,X} ≤ γ` is `HolderBoundOn U X X (L^j) cell f (γ / a_j²) β`.  The
arguments `f c β` are in the order of upstream's `CoreLean.Transports.HolderAt`
(`holderBoundOn_univ_iff`). -/
def HolderBoundOn (U : Config N n) (X T : Finset (Site n)) (s : ℕ) {ι : Type*}
    (cell : ι → Set (Fin 4 → ℤ)) (f : ι → Form0 N n) (c β : ℝ) : Prop :=
  ∀ i x x' γ, x ∈ T → x' ∈ X → IsShortest x x' γ → 0 < d1 x x' → d1 x x' ≤ s →
    (∀ z ∈ boxHull (cell i ∪ (displacement x x' +ᵥ cell i)), ofs x z ∈ X) →
      ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ c * ((d1 x x' : ℝ) / s) ^ β

namespace HolderBoundOn

variable {U U' : Config N n} {X X' T T' : Finset (Site n)} {s s' : ℕ} {β c c' : ℝ} {ι : Type*}
  {cell : ι → Set (Fin 4 → ℤ)} {f g : ι → Form0 N n}

omit [NeZero n] in
/-- The Hölder bound weakens as the constant grows. -/
theorem mono_const (h : HolderBoundOn U X T s cell f c β) (hc : c ≤ c') :
    HolderBoundOn U X T s cell f c' β := fun i x x' γ hx hx' hγ h0 hs hX ↦
  (h i x x' γ hx hx' hγ h0 hs hX).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _))

omit [NeZero n] in
/-- The Hölder bound on `X` restricted to `T` holds on smaller sets. -/
theorem mono (h : HolderBoundOn U X T s cell f c β) (hX : X' ⊆ X) (hT : T' ⊆ T) :
    HolderBoundOn U X' T' s cell f c β := fun i x x' γ hx hx' hγ h0 hs hX' ↦
  h i x x' γ (hT hx) (hX hx') hγ h0 hs fun z hz ↦ hX (hX' z hz)

omit [NeZero n] in
/-- **The Hölder bound is local in the first site**: it holds with the first sites in `T` if every
site of `T` lies in a set `T'` with the bound. -/
theorem of_forall_mem (h : ∀ x ∈ T, ∃ T', x ∈ T' ∧ HolderBoundOn U X T' s cell f c β) :
    HolderBoundOn U X T s cell f c β := fun i x x' γ hx hx' hγ h0 hs hX ↦
  let ⟨_, hxT', hT'⟩ := h x hx
  hT' i x x' γ hxT' hx' hγ h0 hs hX

omit [NeZero n] in
/-- The zero form has every Hölder bound `c ≥ 0`. -/
theorem zero (hc : 0 ≤ c) : HolderBoundOn U X T s cell (0 : ι → Form0 N n) c β :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simpa [Ad] using mul_nonneg hc (Real.rpow_nonneg (by positivity) _)

omit [NeZero n] in
/-- **The Hölder bounds add**: the transport `Ad_{U(γ)}` is linear. -/
theorem add {c' : ℝ} (hf : HolderBoundOn U X T s cell f c β)
    (hg : HolderBoundOn U X T s cell g c' β) : HolderBoundOn U X T s cell (f + g) (c + c') β :=
  fun i x x' γ hx hx' hγ h0 hs hX ↦ by
    have e : Ad (U.hol γ) ((f + g) i x') - (f + g) i x =
        (Ad (U.hol γ) (f i x') - f i x) + (Ad (U.hol γ) (g i x') - g i x) := by
      simp only [Pi.add_apply, Ad_add]
      abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (hf i x x' γ hx hx' hγ h0 hs hX) (hg i x x' γ hx hx' hγ h0 hs hX))

omit [NeZero n] in
/-- **The Hölder bound at a smaller scale** (Core, the third property after
`def:local-divergence-form`): a bound at the scale `s` is a bound with the same constant at
every scale `0 < s' ≤ s`, for `β ≥ 0`. -/
theorem of_scale_le (h : HolderBoundOn U X T s cell f c β) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hs' : 0 < s') (hss : s' ≤ s) : HolderBoundOn U X T s' cell f c β :=
  fun i x x' γ hx hx' hγ h0 hd hX ↦ by
    refine (h i x x' γ hx hx' hγ h0 (hd.trans hss) hX).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hβ) hc)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hs')
      (by exact_mod_cast hss)

/-- **The Hölder seminorm on `X` reads the configuration on the bonds of `X` only**, when the
cells contain their base site and `4s` is less than the period: the shortest paths of the pairs
run in `X` (`IsShortest.mem_of_forall_boxHull`). -/
theorem congr (hU : EqOnBondsIn X U U') (hn : 4 * s < n)
    (hcell : ∀ i, (0 : Fin 4 → ℤ) ∈ cell i) (h : HolderBoundOn U X T s cell f c β) :
    HolderBoundOn U' X T s cell f c β := fun i x x' γ hx hx' hγ h0 hd hX ↦ by
  have hpath := IsShortest.mem_of_forall_boxHull hγ (by omega) (Or.inl (hcell i))
    (Or.inr ⟨0, hcell i, by simp⟩) hX
  rw [← Config.hol_congr hU hpath]
  exact h i x x' γ hx hx' hγ h0 hd hX

end HolderBoundOn

/-- **On the whole torus the Hölder bound is upstream's `CoreLean.Transports.HolderAt`** (Core,
`eq:holder`): all pairs at a distance `0 < |x - x'|₁ ≤ L^j`, all shortest paths. -/
theorem holderBoundOn_univ_iff (S : Blocks.DomSeq n) (U : Config N n) (j : ℕ) {ι : Type*}
    (cell : ι → Set (Fin 4 → ℤ)) (f : ι → Form0 N n) (c β : ℝ) :
    HolderBoundOn U univ univ (S.L ^ j) cell f c β ↔ HolderAt S U j f c β := by
  simp only [HolderBoundOn, HolderAt, mem_univ, true_implies, implies_true, Nat.cast_pow]
  exact ⟨fun h x x' γ hγ h0 hd i ↦ h i x x' γ hγ h0 hd,
    fun h i x x' γ hγ h0 hd ↦ h x x' γ hγ h0 hd i⟩

/-! ### The cells of the components -/

/-- The cell of the value of a `0`-form at a site: the site itself. -/
def siteCell : Set (Fin 4 → ℤ) := {0}

/-- The cell of the component `K_{μν}(x)` of a `2`-form, the plaquette `p_{μν}(x)`, and of the
component `(∇_U A)_{μν}(x)` of the gradient of a `1`-form, the bonds `(x, x + e_ν)` and
`(x + e_μ, x + e_μ + e_ν)`: the offsets of the corners of `p_{μν}(x)`. -/
def plaqCell (μ ν : Fin 4) : Set (Fin 4 → ℤ) :=
  {0, Pi.single μ 1, Pi.single ν 1, Pi.single μ 1 + Pi.single ν 1}

theorem zero_mem_siteCell : (0 : Fin 4 → ℤ) ∈ siteCell := rfl

theorem zero_mem_plaqCell (μ ν : Fin 4) : (0 : Fin 4 → ℤ) ∈ plaqCell μ ν := by
  simp [plaqCell]

/-! ### Linearity of the differences -/

omit [NeZero n] in
/-- `D^*_U` is additive. -/
theorem Ds2_add (a : ℂ) (U : Config N n) (K K' : Form2 N n) :
    Ds2 a U (K + K') = Ds2 a U K + Ds2 a U K' := by
  funext μ x
  simp only [Ds2, Dbw, Pi.add_apply, Ad_add, ← sum_add_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [← smul_add]
    congr 1
    abel
  · simp

omit [NeZero n] in
/-- `D^*_U` is homogeneous. -/
theorem Ds2_smul (a c : ℂ) (U : Config N n) (K : Form2 N n) :
    Ds2 a U (c • K) = c • Ds2 a U K := by
  funext μ x
  simp only [Ds2, Dbw, Pi.smul_apply, Ad_smul, smul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [smul_sub, smul_comm a⁻¹ c]
  · simp

omit [NeZero n] in
/-- `D_U` is additive. -/
theorem D0_add (a : ℂ) (U : Config N n) (ψ ψ' : Form0 N n) :
    D0 a U (ψ + ψ') = D0 a U ψ + D0 a U ψ' := by
  funext μ x
  simp only [D0, Dfw, Pi.add_apply, Ad_add, ← smul_add]
  congr 1
  abel

omit [NeZero n] in
/-- `D_U` is homogeneous. -/
theorem D0_smul (a c : ℂ) (U : Config N n) (ψ : Form0 N n) :
    D0 a U (c • ψ) = c • D0 a U ψ := by
  funext μ x
  simp only [D0, Dfw, Pi.smul_apply, Ad_smul, smul_comm a⁻¹ c, ← smul_sub]

/-! ### The extension by `0` of a form on the bonds of a set -/

/-- **A `1`-form on the bonds of `X`, continued by `0`** to the torus: the second entries of the
pairs on `X` as `1`-forms of the torus (`PairOn.toForm`), as upstream's `formValue` does on the
bonds of a set of the continuum torus. -/
def Form1.ofBondsIn (X : Finset (Site n)) (J : bondsIn X → Mat) : Form1 N n :=
  fun μ x ↦ if h : (μ, x) ∈ bondsIn X then J ⟨(μ, x), h⟩ else 0

theorem Form1.ofBondsIn_of_mem {X : Finset (Site n)} (J : bondsIn X → Mat)
    {b : Fin 4 × Site n} (hb : b ∈ bondsIn X) : Form1.ofBondsIn X J b.1 b.2 = J ⟨b, hb⟩ :=
  dite_eq_left hb

@[simp]
theorem Form1.ofBondsIn_apply {X : Finset (Site n)} (J : bondsIn X → Mat) (b : bondsIn X) :
    Form1.ofBondsIn X J b.1.1 b.1.2 = J b :=
  Form1.ofBondsIn_of_mem J b.2

theorem Form1.ofBondsIn_of_notMem {X : Finset (Site n)} (J : bondsIn X → Mat) {μ : Fin 4}
    {x : Site n} (hb : (μ, x) ∉ bondsIn X) : Form1.ofBondsIn X J μ x = 0 :=
  dite_eq_right_iff.2 fun h ↦ absurd h hb

/-! ### The forms of a second entry -/

variable (N n) in
/-- **The forms of a second entry** (Core, `eq:divergence-form`, `def:local-divergence-form`): a
`2`-form `K`, a `0`-form `ψ` and a `1`-form `p`, in `𝐉 = D^*_U K + D_U ψ + p`. -/
@[ext]
structure SecondEntryForms where
  /-- The `2`-form `K`. -/
  K : Form2 N n
  /-- The `0`-form `ψ`. -/
  ψ : Form0 N n
  /-- The `1`-form `p`. -/
  p : Form1 N n

namespace SecondEntryForms

/-- **`𝐉 = D^*_U K + D_U ψ + p` at the interior bonds of `X`** (Core, `eq:divergence-form` on the
interior bonds, `def:local-divergence-form`), the forms having their values in `𝔤^c` at their cells
in `X` and `K` being a `2`-form (antisymmetric) on the plaquettes of `X`.  The differences are
those of the fine lattice, at the spacing `a`. -/
structure IsFormOf (F : SecondEntryForms N n) (G : GaugeGroup N) (a : ℂ) (U : Config N n)
    (X : Finset (Site n)) (J : bondsIn X → Mat) : Prop where
  /-- `K` has its values in `𝔤^c` on the plaquettes of `X`. -/
  K_mem : ∀ x μ ν, plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lieC
  /-- `K` is a `2`-form on the plaquettes of `X`. -/
  K_antisymm : ∀ x μ ν, plaqCorners x μ ν ⊆ X → F.K ν μ x = -F.K μ ν x
  /-- `ψ` has its values in `𝔤^c` at the sites of `X`. -/
  ψ_mem : ∀ x ∈ X, F.ψ x ∈ G.lieC
  /-- `p` has its values in `𝔤^c` at the interior bonds of `X`. -/
  p_mem : ∀ b ∈ innerBondsIn X, F.p b.1 b.2 ∈ G.lieC
  /-- `eq:divergence-form` at the interior bonds of `X`. -/
  eq : ∀ b (hb : b ∈ innerBondsIn X), J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ =
    Ds2 a U F.K b.1 b.2 + D0 a U F.ψ b.1 b.2 + F.p b.1 b.2

instance : Zero (SecondEntryForms N n) := ⟨⟨0, 0, 0⟩⟩

omit [NeZero n] in
@[simp] theorem zero_K : (0 : SecondEntryForms N n).K = 0 := rfl

omit [NeZero n] in
@[simp] theorem zero_ψ : (0 : SecondEntryForms N n).ψ = 0 := rfl

omit [NeZero n] in
@[simp] theorem zero_p : (0 : SecondEntryForms N n).p = 0 := rfl

instance : Add (SecondEntryForms N n) := ⟨fun F F' ↦ ⟨F.K + F'.K, F.ψ + F'.ψ, F.p + F'.p⟩⟩

instance : SMul ℂ (SecondEntryForms N n) := ⟨fun c F ↦ ⟨c • F.K, c • F.ψ, c • F.p⟩⟩

section Algebra

omit [NeZero n]

variable (F F' : SecondEntryForms N n) (c : ℂ)

@[simp] theorem add_K : (F + F').K = F.K + F'.K := rfl

@[simp] theorem add_ψ : (F + F').ψ = F.ψ + F'.ψ := rfl

@[simp] theorem add_p : (F + F').p = F.p + F'.p := rfl

@[simp] theorem smul_K : (c • F).K = c • F.K := rfl

@[simp] theorem smul_ψ : (c • F).ψ = c • F.ψ := rfl

@[simp] theorem smul_p : (c • F).p = c • F.p := rfl

end Algebra

namespace IsFormOf

variable {F : SecondEntryForms N n} {G : GaugeGroup N} {a : ℂ} {U U' : Config N n}
  {X Y : Finset (Site n)} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- The forms of a second entry on `X` are forms of its restriction to `Y ⊆ X`: the interior
bonds of `Y` are interior bonds of `X`. -/
theorem restrict (h : F.IsFormOf G a U X J) (hY : Y ⊆ X) :
    F.IsFormOf G a U Y fun b ↦ J ⟨b, bondsIn_mono hY b.2⟩ where
  K_mem x μ ν hp := h.K_mem x μ ν (hp.trans hY)
  K_antisymm x μ ν hp := h.K_antisymm x μ ν (hp.trans hY)
  ψ_mem x hx := h.ψ_mem x (hY hx)
  p_mem b hb := h.p_mem b (innerBondsIn_mono hY hb)
  eq b hb := h.eq b (innerBondsIn_mono hY hb)

/-- The divergence form at the interior bonds of `X` reads the configuration on the bonds of `X`
only. -/
theorem congr (hU : EqOnBondsIn X U U') (h : F.IsFormOf G a U X J) :
    F.IsFormOf G a U' X J where
  K_mem := h.K_mem
  K_antisymm := h.K_antisymm
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  eq b hb := by
    rw [h.eq b hb, Ds2_congr _ hU _ hb, D0_congr _ hU _ (innerBondsIn_subset_bondsIn X hb)]

/-- **Forms of two second entries add** to forms of their sum, `𝔤^c` being a complex subspace
(`hG`, Core `lem:lie-algebra`). -/
theorem add (hG : G.LieInput) {F' : SecondEntryForms N n}
    {J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ} (h : F.IsFormOf G a U X J)
    (h' : F'.IsFormOf G a U X J') : (F + F').IsFormOf G a U X (J + J') where
  K_mem x μ ν hp := (G.lieCSubmodule hG).add_mem (h.K_mem x μ ν hp) (h'.K_mem x μ ν hp)
  K_antisymm x μ ν hp := by simp [h.K_antisymm x μ ν hp, h'.K_antisymm x μ ν hp, add_comm]
  ψ_mem x hx := (G.lieCSubmodule hG).add_mem (h.ψ_mem x hx) (h'.ψ_mem x hx)
  p_mem b hb := (G.lieCSubmodule hG).add_mem (h.p_mem b hb) (h'.p_mem b hb)
  eq b hb := by
    simp only [Pi.add_apply, h.eq b hb, h'.eq b hb, add_K, add_ψ, add_p, Ds2_add, D0_add]
    abel

/-- **Forms of a multiple** of a second entry are the multiples of its forms. -/
theorem smul (hG : G.LieInput) (c : ℂ) (h : F.IsFormOf G a U X J) :
    (c • F).IsFormOf G a U X (c • J) where
  K_mem x μ ν hp := (G.lieCSubmodule hG).smul_mem c (h.K_mem x μ ν hp)
  K_antisymm x μ ν hp := by simp [h.K_antisymm x μ ν hp]
  ψ_mem x hx := (G.lieCSubmodule hG).smul_mem c (h.ψ_mem x hx)
  p_mem b hb := (G.lieCSubmodule hG).smul_mem c (h.p_mem b hb)
  eq b hb := by
    simp only [Pi.smul_apply, h.eq b hb, smul_K, smul_ψ, smul_p, Ds2_smul, D0_smul, smul_add]

end IsFormOf

/-- The zero forms are forms of the zero second entry. -/
theorem isFormOf_zero (G : GaugeGroup N) (a : ℂ) (U : Config N n) (X : Finset (Site n)) :
    (0 : SecondEntryForms N n).IsFormOf G a U X 0 where
  K_mem _ _ _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  K_antisymm _ _ _ _ := by simp
  ψ_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  p_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  eq _ _ := by simp [Ds2, Dbw, D0, Dfw, Ad]

/-- **The forms `(0, 0, p)`** of a second entry written as its `1`-form part alone (Core, the first
property after `def:local-divergence-form`; `def:evaluation-pairs`(iv): "a second entry with
`a_i³‖𝐉''(b)‖ ≤ ρ_{0,i}/C_J` at every interior bond is the case `K'' = 0`, `ψ'' = 0`"). -/
def ofP (p : Form1 N n) : SecondEntryForms N n := ⟨0, 0, p⟩

omit [NeZero n] in
@[simp] theorem ofP_K (p : Form1 N n) : (ofP p).K = 0 := rfl

omit [NeZero n] in
@[simp] theorem ofP_ψ (p : Form1 N n) : (ofP p).ψ = 0 := rfl

omit [NeZero n] in
@[simp] theorem ofP_p (p : Form1 N n) : (ofP p).p = p := rfl

/-- **`𝐉 = p` in divergence form**: the forms `(0, 0, p)` are forms of a second entry `𝐉` which
agrees with `p` at the interior bonds of `X`, for `p` with values in `𝔤^c` there. -/
theorem isFormOf_ofP {G : GaugeGroup N} {a : ℂ} {U : Config N n} {X : Finset (Site n)}
    {p : Form1 N n} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (hp : ∀ b ∈ innerBondsIn X, p b.1 b.2 ∈ G.lieC)
    (hJ : ∀ b (hb : b ∈ innerBondsIn X), J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ = p b.1 b.2) :
    (ofP p).IsFormOf G a U X J where
  K_mem _ _ _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  K_antisymm _ _ _ _ := by simp
  ψ_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  p_mem := hp
  eq b hb := by
    rw [hJ b hb]
    simp [Ds2, Dbw, D0, Dfw, Ad]

/-- **The five numbers of `eq:local-divergence-size` are at most `γ`**, at the scale `j`, with the
transports of `U`, on `X`, with the suprema restricted to `T` and the pairs of sites of `X` counted
in `T` when their first site lies in `T` (Core, `def:local-divergence-form`;
`def:pair-space-layers`(i) for `T = X_n`, with the counting of `def:evaluation-pairs`(E4)):
`a_j² ‖K‖_∞`, `a_j² ‖K‖^{(j)}_{β,X}`, `a_j² ‖ψ‖_∞`, `a_j² ‖ψ‖^{(j)}_{β,X}`, `a_j³ ‖p‖_∞`. -/
structure IsOfSizeOn {S : Scales} (F : SecondEntryForms N S.size) (U : Config N S.size)
    (X T : Finset (Site S.size)) (j : ℕ) (β γ : ℝ) : Prop where
  /-- `a_j² ‖K‖_∞ ≤ γ`. -/
  K_le : ∀ x ∈ T, ∀ μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ γ
  /-- `a_j² ‖K‖^{(j)}_{β,X} ≤ γ`. -/
  K_holder : HolderBoundOn U X T (S.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
    (fun i ↦ F.K i.1 i.2) (γ / S.spacing j ^ 2) β
  /-- `a_j² ‖ψ‖_∞ ≤ γ`. -/
  ψ_le : ∀ x ∈ T, x ∈ X → S.spacing j ^ 2 * ‖F.ψ x‖ ≤ γ
  /-- `a_j² ‖ψ‖^{(j)}_{β,X} ≤ γ`. -/
  ψ_holder : HolderBoundOn U X T (S.L ^ j) (fun _ : Unit ↦ siteCell) (fun _ ↦ F.ψ)
    (γ / S.spacing j ^ 2) β
  /-- `a_j³ ‖p‖_∞ ≤ γ` on the interior bonds of `X`. -/
  p_le : ∀ b ∈ innerBondsIn X, b.2 ∈ T → S.spacing j ^ 3 * ‖F.p b.1 b.2‖ ≤ γ

namespace IsOfSizeOn

variable {S : Scales} {F : SecondEntryForms N S.size} {U U' : Config N S.size}
  {X X' T T' : Finset (Site S.size)} {j : ℕ} {β γ γ' : ℝ}

omit [NeZero n] in
/-- The size weakens as the bound grows. -/
theorem mono_const (h : F.IsOfSizeOn U X T j β γ) (hγ : γ ≤ γ') : F.IsOfSizeOn U X T j β γ' where
  K_le x hx μ ν hp := (h.K_le x hx μ ν hp).trans hγ
  K_holder := h.K_holder.mono_const (div_le_div_of_nonneg_right hγ (by positivity))
  ψ_le x hx hX := (h.ψ_le x hx hX).trans hγ
  ψ_holder := h.ψ_holder.mono_const (div_le_div_of_nonneg_right hγ (by positivity))
  p_le b hb hT := (h.p_le b hb hT).trans hγ

omit [NeZero n] in
/-- The size on `X` with the suprema restricted to `T` holds on smaller sets. -/
theorem mono (h : F.IsOfSizeOn U X T j β γ) (hX : X' ⊆ X) (hT : T' ⊆ T) :
    F.IsOfSizeOn U X' T' j β γ where
  K_le x hx μ ν hp := h.K_le x (hT hx) μ ν (hp.trans hX)
  K_holder := h.K_holder.mono hX hT
  ψ_le x hx hX' := h.ψ_le x (hT hx) (hX hX')
  ψ_holder := h.ψ_holder.mono hX hT
  p_le b hb hT' := h.p_le b (innerBondsIn_mono hX hb) (hT hT')

omit [NeZero n] in
/-- **The sizes add**: the forms of a sum are of the sum of the sizes. -/
theorem add {F' : SecondEntryForms N S.size} (h : F.IsOfSizeOn U X T j β γ)
    (h' : F'.IsOfSizeOn U X T j β γ') : (F + F').IsOfSizeOn U X T j β (γ + γ') where
  K_le x hx μ ν hp := by
    rw [add_K, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.K_le x hx μ ν hp) (h'.K_le x hx μ ν hp))
  K_holder := by rw [add_div]; exact h.K_holder.add h'.K_holder
  ψ_le x hx hX := by
    rw [add_ψ, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.ψ_le x hx hX) (h'.ψ_le x hx hX))
  ψ_holder := by rw [add_div]; exact h.ψ_holder.add h'.ψ_holder
  p_le b hb hT := by
    rw [add_p, Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos (S.spacing_pos j) 3).le).trans
      (by rw [mul_add]; exact add_le_add (h.p_le b hb hT) (h'.p_le b hb hT))

/-- The size reads the configuration on the bonds of `X` only, at the scales `j ≤ k`. -/
theorem congr (hU : EqOnBondsIn X U U') (hj : j ≤ S.k)
    (h : F.IsOfSizeOn U X T j β γ) : F.IsOfSizeOn U' X T j β γ where
  K_le := h.K_le
  K_holder := h.K_holder.congr hU (S.four_mul_pow_lt_size hj) fun i ↦ zero_mem_plaqCell i.1 i.2
  ψ_le := h.ψ_le
  ψ_holder := h.ψ_holder.congr hU (S.four_mul_pow_lt_size hj) fun _ ↦ zero_mem_siteCell
  p_le := h.p_le

omit [NeZero n] in
/-- The zero forms are of every size `γ ≥ 0`. -/
theorem zero (U : Config N S.size) (X T : Finset (Site S.size)) (j : ℕ) (β : ℝ) (hγ : 0 ≤ γ) :
    (0 : SecondEntryForms N S.size).IsOfSizeOn U X T j β γ :=
  ⟨fun _ _ _ _ _ ↦ by simpa using hγ, HolderBoundOn.zero (div_nonneg hγ (by positivity)),
    fun _ _ _ ↦ by simpa using hγ, HolderBoundOn.zero (div_nonneg hγ (by positivity)),
    fun _ _ _ ↦ by simpa using hγ⟩

omit [NeZero n] in
/-- **The size is local in the sites of `T`**: it holds on `T` if every site of `T` lies in a set
`T'` on which it holds (the suprema and the pairs are counted by their base or first site). -/
theorem of_forall_mem (h : ∀ x ∈ T, ∃ T', x ∈ T' ∧ F.IsOfSizeOn U X T' j β γ) :
    F.IsOfSizeOn U X T j β γ where
  K_le x hx := let ⟨_, hxT', hT'⟩ := h x hx; hT'.K_le x hxT'
  K_holder := HolderBoundOn.of_forall_mem fun x hx ↦
    let ⟨T', hxT', hT'⟩ := h x hx; ⟨T', hxT', hT'.K_holder⟩
  ψ_le x hx := let ⟨_, hxT', hT'⟩ := h x hx; hT'.ψ_le x hxT'
  ψ_holder := HolderBoundOn.of_forall_mem fun x hx ↦
    let ⟨T', hxT', hT'⟩ := h x hx; ⟨T', hxT', hT'.ψ_holder⟩
  p_le b hb hT := let ⟨_, hxT', hT'⟩ := h b.2 hT; hT'.p_le b hb hxT'

omit [NeZero n] in
/-- **A smaller scale** (Core, the third property after `def:local-divergence-form`): forms of the
size `γ ≥ 0` at the scale `j` are of the size `(a_i/a_j)² γ` at every scale `i ≤ j`, for an
exponent `β ≥ 0`. -/
theorem of_scale_le {i : ℕ} (hs : F.IsOfSizeOn U X T j β γ) (hij : i ≤ j) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) : F.IsOfSizeOn U X T i β ((S.spacing i / S.spacing j) ^ 2 * γ) := by
  have hi := S.spacing_pos i
  have hj := S.spacing_pos j
  have hr0 : 0 ≤ S.spacing i / S.spacing j := by positivity
  have hr1 : S.spacing i / S.spacing j ≤ 1 := (div_le_one hj).2 (S.spacing_monotone hij)
  have hc : (S.spacing i / S.spacing j) ^ 2 * γ / S.spacing i ^ 2 = γ / S.spacing j ^ 2 := by
    field_simp
  have hpow : S.L ^ i ≤ S.L ^ j := Nat.pow_le_pow_right S.L_pos hij
  have hsq : ∀ t : ℝ,
      S.spacing i ^ 2 * t = (S.spacing i / S.spacing j) ^ 2 * (S.spacing j ^ 2 * t) :=
    fun t ↦ by field_simp
  refine ⟨fun x hx μ ν hp ↦ ?_, ?_, fun x hx hX ↦ ?_, ?_, fun b hb hT ↦ ?_⟩
  · rw [hsq]
    exact mul_le_mul_of_nonneg_left (hs.K_le x hx μ ν hp) (by positivity)
  · rw [hc]
    exact hs.K_holder.of_scale_le (div_nonneg hγ (by positivity)) hβ (pow_pos S.L_pos i) hpow
  · rw [hsq]
    exact mul_le_mul_of_nonneg_left (hs.ψ_le x hx hX) (by positivity)
  · rw [hc]
    exact hs.ψ_holder.of_scale_le (div_nonneg hγ (by positivity)) hβ (pow_pos S.L_pos i) hpow
  · have e : S.spacing i ^ 3 * ‖F.p b.1 b.2‖ =
        (S.spacing i / S.spacing j) ^ 3 * (S.spacing j ^ 3 * ‖F.p b.1 b.2‖) := by
      field_simp
    rw [e]
    calc (S.spacing i / S.spacing j) ^ 3 * (S.spacing j ^ 3 * ‖F.p b.1 b.2‖)
        ≤ (S.spacing i / S.spacing j) ^ 3 * γ :=
          mul_le_mul_of_nonneg_left (hs.p_le b hb hT) (by positivity)
      _ ≤ (S.spacing i / S.spacing j) ^ 2 * γ := by
          refine mul_le_mul_of_nonneg_right ?_ hγ
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) hr1

end IsOfSizeOn

omit [NeZero n] in
/-- **The size of the forms `(0, 0, p)`** is that of `p`: they are of the size `γ ≥ 0` if
`a_j³‖p‖ ≤ γ` at the interior bonds of `X` with a site in `T`. -/
theorem isOfSizeOn_ofP {S : Scales} {U : Config N S.size} {X T : Finset (Site S.size)} {j : ℕ}
    {β γ : ℝ} {p : Form1 N S.size} (hγ : 0 ≤ γ)
    (hp : ∀ b ∈ innerBondsIn X, b.2 ∈ T → S.spacing j ^ 3 * ‖p b.1 b.2‖ ≤ γ) :
    (ofP p).IsOfSizeOn U X T j β γ :=
  ⟨fun _ _ _ _ _ ↦ by simpa using hγ, HolderBoundOn.zero (div_nonneg hγ (by positivity)),
    fun _ _ _ ↦ by simpa using hγ, HolderBoundOn.zero (div_nonneg hγ (by positivity)), hp⟩

end SecondEntryForms

/-! ### Second entries of a given size on a set -/

/-- **A second entry of the size `γ` at the scale `j` on `X`** (Core,
`def:local-divergence-form`), with respect to the configuration `U` (the real part of a pair) and
with the Hölder exponent `β = β_d`: there are forms `K`, `ψ`, `p` with values in `𝔤^c`, `K` a
`2`-form on the plaquettes of `X`, such that `𝐉 = D^*_U K + D_U ψ + p` on the interior bonds of
`X` (with the differences at the fine spacing `a₀`) and the five numbers
`a_j² ‖K‖_∞, a_j² ‖K‖^{(j)}_{β,X}, a_j² ‖ψ‖_∞, a_j² ‖ψ‖^{(j)}_{β,X}, a_j³ ‖p‖_∞` of
`eq:local-divergence-size` are at most `γ`.  No condition is imposed on `𝐉` at the bonds of `X`
which are not interior.  The configuration is one on the torus; only its values on the bonds of
`X` enter (`HasDivergenceSize.congr`). -/
def HasDivergenceSize (G : GaugeGroup N) (S : Scales) (U : Config N S.size)
    (X : Finset (Site S.size)) (j : ℕ) (β γ : ℝ) (J : bondsIn X → Mat) : Prop :=
  ∃ F : SecondEntryForms N S.size, F.IsFormOf G (S.spacing 0) U X J ∧ F.IsOfSizeOn U X X j β γ

namespace HasDivergenceSize

variable {G : GaugeGroup N} {S : Scales} {U U' : Config N S.size} {X Y : Finset (Site S.size)}
  {i j : ℕ} {β γ γ' : ℝ} {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- The size increases with the bound. -/
theorem mono_const (h : HasDivergenceSize G S U X j β γ J) (hγ : γ ≤ γ') :
    HasDivergenceSize G S U X j β γ' J :=
  let ⟨F, hF, hs⟩ := h; ⟨F, hF, hs.mono_const hγ⟩

/-- **The sizes add** (Core, the joining of forms after `def:local-divergence-form` uses it): the
sum of second entries of the sizes `γ` and `γ'` is of the size `γ + γ'`, with the sums of the
forms. -/
theorem add (hG : G.LieInput) {J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (h : HasDivergenceSize G S U X j β γ J) (h' : HasDivergenceSize G S U X j β γ' J') :
    HasDivergenceSize G S U X j β (γ + γ') (J + J') :=
  let ⟨F, hF, hs⟩ := h; let ⟨F', hF', hs'⟩ := h'; ⟨F + F', hF.add hG hF', hs.add hs'⟩

/-- **Restriction** (Core, the second property after `def:local-divergence-form`): the
restriction to `Y ⊆ X` of a second entry of the size `γ` on `X` is of the size `γ` on `Y`, with
the same forms; the interior bonds of `Y` are interior bonds of `X`. -/
theorem restrict (h : HasDivergenceSize G S U X j β γ J) (hY : Y ⊆ X) :
    HasDivergenceSize G S U Y j β γ fun b ↦ J ⟨b, bondsIn_mono hY b.2⟩ :=
  let ⟨F, hF, hs⟩ := h; ⟨F, hF.restrict hY, hs.mono hY hY⟩

/-- **Only the configuration on the bonds of `X` enters**, at the scales `j ≤ k`: the
divergence form at the interior bonds and the transports of the Hölder seminorm read it there. -/
theorem congr (hU : EqOnBondsIn X U U') (hj : j ≤ S.k)
    (h : HasDivergenceSize G S U X j β γ J) : HasDivergenceSize G S U' X j β γ J :=
  let ⟨F, hF, hs⟩ := h; ⟨F, hF.congr hU, hs.congr hU hj⟩

/-- **A small second entry is of the size `γ`** (Core, the first property after
`def:local-divergence-form`): a `1`-form with values in `𝔤^c` and `a_j³ ‖𝐉‖_∞ ≤ γ` on the interior
bonds of `X` is of the size `γ`, with `K = 0`, `ψ = 0` and `p = 𝐉`. -/
theorem of_norm_le (hγ : 0 ≤ γ)
    (hJ : ∀ b (hb : b ∈ innerBondsIn X), J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ ∈ G.lieC ∧
      S.spacing j ^ 3 * ‖J ⟨b, innerBondsIn_subset_bondsIn X hb⟩‖ ≤ γ) :
    HasDivergenceSize G S U X j β γ J := by
  have hp : ∀ b (hb : b ∈ innerBondsIn X),
      Form1.ofBondsIn X J b.1 b.2 = J ⟨b, innerBondsIn_subset_bondsIn X hb⟩ :=
    fun b hb ↦ Form1.ofBondsIn_of_mem J (innerBondsIn_subset_bondsIn X hb)
  exact ⟨SecondEntryForms.ofP (Form1.ofBondsIn X J),
    SecondEntryForms.isFormOf_ofP (fun b hb ↦ by rw [hp b hb]; exact (hJ b hb).1)
      fun b hb ↦ (hp b hb).symm,
    SecondEntryForms.isOfSizeOn_ofP hγ fun b hb _ ↦ by rw [hp b hb]; exact (hJ b hb).2⟩

/-- **A smaller scale** (Core, the third property after `def:local-divergence-form`): a second
entry of the size `γ ≥ 0` at the scale `j` is of the size `(a_i/a_j)² γ` at every scale `i ≤ j`,
for an exponent `β ≥ 0`, with the same forms. -/
theorem of_scale_le (h : HasDivergenceSize G S U X j β γ J) (hij : i ≤ j) (hγ : 0 ≤ γ)
    (hβ : 0 ≤ β) : HasDivergenceSize G S U X i β ((S.spacing i / S.spacing j) ^ 2 * γ) J :=
  let ⟨F, hF, hs⟩ := h
  ⟨F, hF, hs.of_scale_le hij hγ hβ⟩

end HasDivergenceSize

end WilsonLoop

end CoreLean
