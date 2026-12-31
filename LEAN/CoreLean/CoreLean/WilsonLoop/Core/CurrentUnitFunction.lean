module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.CurrentOffsets
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The remainder of the current at the trivial configuration as a function of unit values

Supplement `S-lem:two-lattice-current` (iii), Step 1.  The remainder `𝐅(1, 𝐁)` of the current of
`e^{ia𝐁}` (Core `lem:current-expansion`) at a bond `(ν, x)` of a lattice of the spacing `a` is
`a⁻³ φ_ν` of the unit values `a 𝐁(κ, x + w)`, with one function `φ_ν` for all the lattices and all
the spacings.  Here `φ_ν` is `unitCurrentRemainder hG ν`, a formula of the values at the integer
offsets `w ∈ ℤ⁴`, as `offsetCurrent` is for the current itself.  It reads the bonds of the
plaquettes of the star of the bond only (`currentStar ν`), is holomorphic, and has the bound
`eq:current-remainder` from the values on the star and those of their differences which this
estimate uses (`currentStarDiffs ν`).

On the affine data `B(κ, w) = g_κ + Σ_λ w_λ G_{λκ}` it is the function `Φ_ν(g, G)`
(`affineCurrentRemainder`), to which the weighted Taylor expansion of
`CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.WeightedCubic` applies: it is holomorphic, bounded
by `C₈ c₆²` for `|g| + 2|G| ≤ c₆`, and `Φ_ν(s g, s² G) = O(|s|³)`.

## Main definitions

* `currentStar ν`, `currentStarDiffs ν`: the bonds of the plaquettes of the star of the bond
  `(ν, 0)`, and the differences of the values there which `eq:current-remainder` uses.
* `unitCurrentRemainder hG ν`: the function `φ_ν` of the unit values.
* `affineOffsets g G`: the affine data `g_κ + Σ_λ w_λ G_{λκ}`.
* `affineCurrentRemainder hG ν`: the function `Φ_ν` of `(g, G)` with values in `𝔤^c`.

## Main statements

* `pow_three_smul_currentRemainder`: `a³ 𝐅_a(U, A) = 𝐅_1(U, aA)`, for every configuration `U`.
* `pow_three_smul_currentRemainder_one`: `a³ 𝐅(1, 𝐁)(ν, x) = φ_ν((a 𝐁(κ, x + w))_{(κ, w)})`.
* `dependsOn_unitCurrentRemainder`, `analyticAt_unitCurrentRemainder`,
  `differentiable_unitCurrentRemainder_star`: `φ_ν` reads the star only, and is holomorphic.
* `norm_unitCurrentRemainder_le`: `‖φ_ν(B)‖ ≤ 512N((m₀ + m₁)m₁ + m₀³)`.
* `analyticOnNhd_affineCurrentRemainder`, `norm_affineCurrentRemainder_le`,
  `affineCurrentRemainder_smul_isBigO`: the three properties of `Φ_ν`.

## Implementation notes

* The function `φ_ν` is entire in the matrix values; the radius `c₆ = (48√N)⁻¹` of the source enters
  the bounds only.  The constant is `C₈ = 512N`, that of `norm_currentRemainder_one_le_of_le_on`.
* The bounds hold for values in `𝔤^c`: off `𝔤^c` the projection in the curvature leaves a linear
  part in the remainder.  So `Φ_ν` is a function on `(𝔤^c)⁴ × (𝔤^c)^{4 × 4}`.

## References

* Supplement `S-lem:two-lattice-current` (iii), Step 1.
* Core `lem:current-expansion`(i), `eq:current-remainder`, `def:differences`, `def:current`.
-/

@[expose] public section

open Finset Asymptotics

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The star of a bond in integer offsets -/

/-- **The bonds of the plaquettes of the star of the bond `(μ, 0)`**, in integer offsets: the four
bonds `(κ, w)` of each of the plaquettes `p_{νμ}(0)`, `p_{νμ}(-e_ν)`, `ν ≠ μ`. -/
def currentStar (μ : Fin 4) : Finset (Fin 4 × (Fin 4 → ℤ)) :=
  (univ.erase μ).biUnion fun ν ↦ ({0, Pi.single ν (-1)} : Finset (Fin 4 → ℤ)).biUnion fun w ↦
    {(ν, w), (μ, w + Pi.single ν 1), (ν, w + Pi.single μ 1), (μ, w)}

/-- **The differences of the values on the star which `eq:current-remainder` uses**: `(κ, λ, w)`
stands for the difference `B(λ, w + e_κ) - B(λ, w)`; at the plaquettes `p_{νμ}(w)`,
`w ∈ {0, -e_ν}`, those of `B_μ` along `ν` and of `B_ν` along `μ`, and that of `B_ν` along `ν` at
`-e_ν`. -/
def currentStarDiffs (μ : Fin 4) : Finset (Fin 4 × Fin 4 × (Fin 4 → ℤ)) :=
  (univ.erase μ).biUnion fun ν ↦ insert (ν, ν, Pi.single ν (-1))
    (({0, Pi.single ν (-1)} : Finset (Fin 4 → ℤ)).biUnion fun w ↦ {(ν, μ, w), (μ, ν, w)})

/-- A property of the bonds of the star, plaquette by plaquette. -/
theorem forall_mem_currentStar {μ : Fin 4} {P : Fin 4 × (Fin 4 → ℤ) → Prop} :
    (∀ b ∈ currentStar μ, P b) ↔ ∀ ν, ν ≠ μ → ∀ w : Fin 4 → ℤ, w = 0 ∨ w = Pi.single ν (-1) →
      P (ν, w) ∧ P (μ, w + Pi.single ν 1) ∧ P (ν, w + Pi.single μ 1) ∧ P (μ, w) := by
  simp only [currentStar, mem_biUnion, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
  constructor
  · exact fun h ν hν w hw ↦ ⟨h _ ⟨ν, hν, w, hw, by simp⟩, h _ ⟨ν, hν, w, hw, by simp⟩,
      h _ ⟨ν, hν, w, hw, by simp⟩, h _ ⟨ν, hν, w, hw, by simp⟩⟩
  · rintro h b ⟨ν, hν, w, hw, hb⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h ν hν w hw
    rcases hb with rfl | rfl | rfl | rfl <;> assumption

/-- A property of the differences on the star, plaquette by plaquette. -/
theorem forall_mem_currentStarDiffs {μ : Fin 4} {P : Fin 4 × Fin 4 × (Fin 4 → ℤ) → Prop} :
    (∀ d ∈ currentStarDiffs μ, P d) ↔ ∀ ν, ν ≠ μ → P (ν, ν, Pi.single ν (-1)) ∧
      ∀ w : Fin 4 → ℤ, w = 0 ∨ w = Pi.single ν (-1) → P (ν, μ, w) ∧ P (μ, ν, w) := by
  simp only [currentStarDiffs, mem_biUnion, mem_erase, mem_univ, and_true, mem_insert,
    mem_singleton]
  constructor
  · exact fun h ν hν ↦ ⟨h _ ⟨ν, hν, .inl rfl⟩, fun w hw ↦
      ⟨h _ ⟨ν, hν, .inr ⟨w, hw, by simp⟩⟩, h _ ⟨ν, hν, .inr ⟨w, hw, by simp⟩⟩⟩⟩
  · rintro h d ⟨ν, hν, rfl | ⟨w, hw, rfl | rfl⟩⟩
    · exact (h ν hν).1
    · exact ((h ν hν).2 w hw).1
    · exact ((h ν hν).2 w hw).2

/-- The offsets of the star lie in `{-1, 0, 1}⁴`. -/
theorem currentStar_subset_offsetBox (μ : Fin 4) :
    (currentStar μ : Set (Fin 4 × (Fin 4 → ℤ))) ⊆ offsetBox (Fin 4) 1 := by
  refine forall_mem_currentStar.2 fun ν hν w hw ↦ ?_
  have h1 (κ : Fin 4) (c : ℤ) (hc : |c| ≤ 1) (i : Fin 4) : |(Pi.single κ c : Fin 4 → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp [hc]
  have h2 (κ : Fin 4) (hκ : κ ≠ ν ∨ κ = ν) (i : Fin 4) :
      |(Pi.single ν (-1) + Pi.single κ 1 : Fin 4 → ℤ) i| ≤ 1 := by
    rcases hκ with hκ | rfl
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp_all
    · rw [← Pi.single_add, neg_add_cancel, Pi.single_zero]
      simp
  rcases hw with rfl | rfl
  · exact ⟨by simp, by simpa using h1 ν 1 (by simp), by simpa using h1 μ 1 (by simp), by simp⟩
  · exact ⟨h1 ν _ (by simp), h2 ν (.inr rfl), h2 μ (.inl hν.symm), h1 ν _ (by simp)⟩

/-- **`|m|₁ ≤ 2` for the offsets `m` of the star** (Supplement `S-lem:two-lattice-current` (iii),
Step 1). -/
theorem sum_abs_le_two_of_mem_currentStar {μ : Fin 4} :
    ∀ b ∈ currentStar μ, ∑ i, |b.2 i| ≤ 2 := by
  have h1 (κ : Fin 4) (c : ℤ) : ∑ i, |(Pi.single κ c : Fin 4 → ℤ) i| = |c| := by
    simp [Pi.single_apply, apply_ite abs]
  have h2 (v w : Fin 4 → ℤ) : ∑ i, |(v + w) i| ≤ ∑ i, |v i| + ∑ i, |w i| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ abs_add_le _ _
  refine forall_mem_currentStar.2 fun ν _ w hw ↦ ?_
  have hw1 : ∑ i, |w i| ≤ 1 := by rcases hw with rfl | rfl <;> simp [h1]
  have h3 (κ : Fin 4) := (h2 w (Pi.single κ 1)).trans (add_le_add hw1 (h1 κ 1).le)
  exact ⟨hw1.trans one_le_two, by simpa using h3 ν, by simpa using h3 μ, hw1.trans one_le_two⟩

/-! ### Differences of the values at the offsets -/

/-- **The difference `B(λ, w + e_κ) - B(λ, w)` of the values at the integer offsets**, at the
spacing one. -/
def offsetDiff {V : Type*} [AddCommGroup V] (B : Fin 4 × (Fin 4 → ℤ) → V) (κ l : Fin 4)
    (w : Fin 4 → ℤ) : V :=
  B (l, w + Pi.single κ 1) - B (l, w)

/-- **At `U = 1` the forward difference of a form is `a⁻¹` times that of its values at the
offsets.** -/
theorem Dfw_one_ofs {n : ℕ} [NeZero n] (a : ℂ) (A : Form1 N n) (κ l : Fin 4) (x : Site n)
    (w : Fin 4 → ℤ) :
    Dfw a 1 κ (A l) (ofs x w) = a⁻¹ • offsetDiff (fun b ↦ A b.1 (ofs x b.2)) κ l w := by
  simp only [Dfw, offsetDiff, ofs_add_single, one_smul, Pi.one_apply, Ad_one]

/-! ### The function of the unit values -/

variable (hG : G.LieInput)

/-- **The remainder of the current at `U = 1` as a function `φ_μ` of the unit values** (Supplement
`S-lem:two-lattice-current` (iii), Step 1): the current at the bond `(μ, 0)` of the configuration
`e^{iB}` of the values `B` at the integer offsets, at the spacing one, minus
`D^*D B = Σ_{ν ≠ μ} ((D B)_{νμ}(-e_ν) - (D B)_{νμ}(0))`.  Neither a lattice nor a spacing enters. -/
def unitCurrentRemainder (μ : Fin 4) (B : Fin 4 × (Fin 4 → ℤ) → Mat) : Mat :=
  offsetCurrent 1 hG (fun b ↦ expU (Complex.I • B b)) μ -
    ∑ ν, if ν ≠ μ then
      (offsetDiff B ν μ (Pi.single ν (-1)) - offsetDiff B μ ν (Pi.single ν (-1))) -
        (offsetDiff B ν μ 0 - offsetDiff B μ ν 0)
    else 0

/-- **`a³ 𝐅_a(U, A) = 𝐅_1(U, aA)`**: the curvature carries the factor `a⁻²`, each of `D` and `D^*`
the factor `a⁻¹` (Supplement `S-lem:two-lattice-current` (iii), Step 1), for every configuration
`U`. -/
theorem pow_three_smul_currentRemainder {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0) (U : Config N n)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    a ^ 3 • currentRemainder a hG U A μ x = currentRemainder 1 hG U (a • A) μ x := by
  have hJ (V : Config N n) : a ^ 3 • current a hG V μ x = current 1 hG V μ x := by
    simp only [current, Ds2, smul_sum, smul_ite, smul_zero]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · simp only [Dbw, curv, Ad_smul, ← smul_sub, smul_smul]
      congr 1
      field_simp
    · rfl
  have hD : a ^ 3 • Ds2 a U (D1 a U A) μ x = Ds2 1 U (D1 1 U (a • A)) μ x := by
    simp only [Ds2, smul_sum, smul_ite, smul_zero]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · simp only [Dbw, D1, Dfw, Pi.smul_apply, Ad_smul, ← smul_sub, smul_smul]
      congr 1
      field_simp
    · rfl
  have hU : expMul a A U = expMul 1 (a • A) U := by
    funext κ y
    simp only [CoreLean.expMul, mul_one, Pi.smul_apply, smul_smul]
  simp only [currentRemainder, smul_sub, hJ, hD, hU]

/-- The remainder at the spacing one and `U = 1` is `φ_μ` of the values at the offsets. -/
theorem currentRemainder_one_one {n : ℕ} [NeZero n] (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    currentRemainder 1 hG 1 A μ x = unitCurrentRemainder hG μ fun b ↦ A b.1 (ofs x b.2) := by
  have h0 : current 1 hG (1 : Config N n) μ x = 0 := by
    simp [current, Ds2, Dbw, curv, plaq_eq, imW, Ad, piProj]
  have hJ : current 1 hG (expMul 1 A 1) μ x =
      offsetCurrent 1 hG (fun b ↦ expU (Complex.I • A b.1 (ofs x b.2))) μ := by
    rw [current_apply_eq_offsetCurrent]
    simp only [CoreLean.expMul, mul_one, Pi.one_apply]
    rfl
  have hD (ν : Fin 4) : x - unit n ν = ofs x (Pi.single ν (-1)) := by
    have := ofs_add_single x 0 ν (-1)
    rw [zero_add, ofs_zero] at this
    rw [this, neg_one_smul, sub_eq_add_neg]
  rw [currentRemainder, h0, sub_zero, hJ, unitCurrentRemainder]
  congr 1
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · nth_rw 2 [← ofs_zero x]
    simp only [Dbw, D1, hD, Dfw_one_ofs, ofs_zero]
    have e : Dfw 1 1 ν (A μ) x = offsetDiff (fun b ↦ A b.1 (ofs x b.2)) ν μ 0 := by
      simpa [ofs_zero] using Dfw_one_ofs 1 A ν μ x 0
    have e' : Dfw 1 1 μ (A ν) x = offsetDiff (fun b ↦ A b.1 (ofs x b.2)) μ ν 0 := by
      simpa [ofs_zero] using Dfw_one_ofs 1 A μ ν x 0
    simp [Config.val, e, e']
  · rfl

/-- **One function for all lattices** (Supplement `S-lem:two-lattice-current` (iii), Step 1): on
every lattice, at every spacing `a ≠ 0`, `a³ 𝐅(1, 𝐁)(μ, x) = φ_μ((a 𝐁(κ, x + w))_{(κ, w)})`. -/
theorem pow_three_smul_currentRemainder_one {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    a ^ 3 • currentRemainder a hG 1 A μ x =
      unitCurrentRemainder hG μ fun b ↦ a • A b.1 (ofs x b.2) := by
  rw [pow_three_smul_currentRemainder hG ha, currentRemainder_one_one]
  rfl

/-- **`φ_μ` reads the bonds of the plaquettes of the star only.** -/
theorem dependsOn_unitCurrentRemainder (μ : Fin 4) :
    DependsOn (unitCurrentRemainder hG μ) (currentStar μ : Set (Fin 4 × (Fin 4 → ℤ))) := by
  intro B B' h
  have h' := forall_mem_currentStar.1 h
  have hP (ν : Fin 4) (hν : ν ≠ μ) (w : Fin 4 → ℤ) (hw : w = 0 ∨ w = Pi.single ν (-1)) :
      offsetPlaq (fun b ↦ expU (Complex.I • B b)) ν μ w =
        offsetPlaq (fun b ↦ expU (Complex.I • B' b)) ν μ w := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h' ν hν w hw
    refine dependsOn_offsetPlaq ν μ w ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · change expU (Complex.I • B (ν, w + 0)) = expU (Complex.I • B' (ν, w + 0))
      rw [add_zero, h₁]
    · exact congrArg (fun X ↦ expU (Complex.I • X)) h₂
    · exact congrArg (fun X ↦ expU (Complex.I • X)) h₃
    · change expU (Complex.I • B (μ, w + 0)) = expU (Complex.I • B' (μ, w + 0))
      rw [add_zero, h₄]
  simp only [unitCurrentRemainder, offsetCurrent]
  congr 1 <;> refine sum_congr rfl fun ν _ ↦ ?_ <;> split_ifs with hν <;> try rfl
  · rw [hP ν hν _ (.inl rfl), hP ν hν _ (.inr rfl), (h' ν hν _ (.inr rfl)).1]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h' ν hν _ (.inl rfl)
    obtain ⟨k₁, k₂, k₃, k₄⟩ := h' ν hν _ (.inr rfl)
    simp only [offsetDiff, h₁, h₂, h₃, h₄, k₁, k₂, k₃, k₄]

/-- `φ_μ` is the remainder on the lattice of side `3`, at the origin: the offsets in `{-1, 0, 1}⁴`
are the signed representatives of the sites. -/
theorem unitCurrentRemainder_eq_currentRemainder (μ : Fin 4) (B : Fin 4 × (Fin 4 → ℤ) → Mat) :
    unitCurrentRemainder hG μ B =
      currentRemainder 1 hG 1 (fun κ (y : Site 3) ↦ B (κ, ZMod.piValMinAbs y)) μ 0 := by
  rw [currentRemainder_one_one]
  refine dependsOn_unitCurrentRemainder hG μ fun b hb ↦ ?_
  have e : ofs (0 : Site 3) b.2 = fun i ↦ (b.2 i : ZMod (2 * 1 + 1)) := zero_add _
  simp only [e, piValMinAbs_intCast_of_abs_le (currentStar_subset_offsetBox μ hb)]

/-- **`φ_μ` is holomorphic** (Supplement `S-lem:two-lattice-current` (iii), Step 1): along every
family of unit values which are analytic in the parameter. -/
theorem analyticAt_unitCurrentRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : E → Fin 4 × (Fin 4 → ℤ) → Mat} {p₀ : E} (hB : ∀ b, AnalyticAt ℂ (fun p ↦ B p b) p₀)
    (μ : Fin 4) : AnalyticAt ℂ (fun p ↦ unitCurrentRemainder hG μ (B p)) p₀ := by
  simp only [unitCurrentRemainder_eq_currentRemainder, currentRemainder]
  have hJ := analyticAt_current (n := 3) 1 hG
    (U := fun p ↦ expMul 1 (fun κ y ↦ B p (κ, ZMod.piValMinAbs y)) 1) (p₀ := p₀) fun κ y ↦ by
      simp only [CoreLean.expMul, Pi.one_apply, mul_one, expU_val]
      have h : AnalyticAt ℂ (fun p ↦ Complex.I • B p (κ, ZMod.piValMinAbs y)) p₀ :=
        (hB _).fun_const_smul
      exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h
  refine ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ μ) 0).sub analyticAt_const).sub ?_
  simp only [Ds2, Dbw, D1, Dfw, Config.val, Pi.one_apply, inv_one, ite_self, Ad_one,
    one_smul]
  refine Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  split_ifs
  · exact (((hB _).sub (hB _)).sub ((hB _).sub (hB _))).sub
      (((hB _).sub (hB _)).sub ((hB _).sub (hB _)))
  · exact analyticAt_const

/-- **`φ_μ` as a holomorphic function on the finite dimensional space of the values on the star**
(Supplement `S-lem:two-lattice-current` (iii), Step 1); the source uses it for `‖B(b')‖ ≤ c₆`. -/
theorem differentiable_unitCurrentRemainder_star (μ : Fin 4) :
    Differentiable ℂ fun B : currentStar μ → Mat ↦
      unitCurrentRemainder hG μ fun b ↦ if h : b ∈ currentStar μ then B ⟨b, h⟩ else 0 := by
  refine fun B ↦ (analyticAt_unitCurrentRemainder hG (fun b ↦ ?_) μ).differentiableAt
  split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : currentStar μ ↦ Mat) ⟨b, h⟩).analyticAt B
  · exact analyticAt_const

/-- **The bound of `φ_μ`** (Supplement `S-lem:two-lattice-current` (iii), Step 1; Core
`eq:current-remainder` at the spacing one): for values in `𝔤^c`, at most `m₀ ≤ (48√N)⁻¹` on the star
and with the differences `currentStarDiffs μ` at most `m₁`,
`‖φ_μ(B)‖ ≤ 512N((m₀ + m₁)m₁ + m₀³)`. -/
theorem norm_unitCurrentRemainder_le [NeZero N] {μ : Fin 4} {B : Fin 4 × (Fin 4 → ℤ) → Mat}
    (hB : ∀ b, B b ∈ G.lieC) {m₀ m₁ : ℝ} (h₀ : ∀ b ∈ currentStar μ, ‖B b‖ ≤ m₀)
    (h₁ : ∀ d ∈ currentStarDiffs μ, ‖offsetDiff B d.1 d.2.1 d.2.2‖ ≤ m₁)
    (hsmall : m₀ ≤ 1 / (48 * Real.sqrt N)) :
    ‖unitCurrentRemainder hG μ B‖ ≤ 512 * N * ((m₀ + m₁) * m₁ + m₀ ^ 3) := by
  have h₀' := forall_mem_currentStar.1 h₀
  have h₁' := forall_mem_currentStarDiffs.1 h₁
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (h₀' ν₀ hν₀ 0 (.inl rfl)).1
  have hm₁ : 0 ≤ m₁ := (norm_nonneg _).trans (h₁' ν₀ hν₀).1
  set A : Form1 N 3 := fun κ y ↦ B (κ, ZMod.piValMinAbs y) with hAdef
  -- the values and the differences of `A` at the offsets of the star
  have hA {b : Fin 4 × (Fin 4 → ℤ)} (hb : b ∈ currentStar μ) : A b.1 (ofs 0 b.2) = B b := by
    have e : ofs (0 : Site 3) b.2 = fun i ↦ (b.2 i : ZMod (2 * 1 + 1)) := zero_add _
    simp only [hAdef, e, piValMinAbs_intCast_of_abs_le (currentStar_subset_offsetBox μ hb)]
  have hA' := forall_mem_currentStar.1 fun b hb ↦ hA hb
  have hofs (ν : Fin 4) (y : Site 3) (hy : y ∈ ({0, 0 - unit 3 ν} : Finset (Site 3))) :
      ∃ w : Fin 4 → ℤ, (w = 0 ∨ w = Pi.single ν (-1)) ∧ y = ofs 0 w := by
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨0, .inl rfl, (ofs_zero _).symm⟩
    · refine ⟨Pi.single ν (-1), .inr rfl, ?_⟩
      have := ofs_add_single (0 : Site 3) 0 ν (-1)
      rw [zero_add, ofs_zero, neg_one_smul] at this
      rw [this, mem_singleton.1 hy, sub_eq_add_neg]
  have hstep (w : Fin 4 → ℤ) (κ : Fin 4) :
      ofs (0 : Site 3) w + unit 3 κ = ofs 0 (w + Pi.single κ 1) := by
    rw [ofs_add_single, one_smul]
  have hTr (Z : Mat) : ‖Ad (1 : GLN) Z‖ ≤ 2 * ‖Z‖ := by
    rw [Ad_one]
    linarith [norm_nonneg Z]
  have hD {κ l : Fin 4} {w : Fin 4 → ℤ} (h : A l (ofs 0 (w + Pi.single κ 1)) =
      B (l, w + Pi.single κ 1)) (h' : A l (ofs 0 w) = B (l, w)) (hd : ‖offsetDiff B κ l w‖ ≤ m₁) :
      ‖Dfw 1 1 κ (A l) (ofs 0 w)‖ ≤ m₁ := by
    rwa [Dfw_one_ofs, inv_one, one_smul, offsetDiff, h, h']
  rw [unitCurrentRemainder_eq_currentRemainder]
  have h := norm_currentRemainder_le 1 hG one_ne_zero (1 : Config N 3)
    (fun _ _ ↦ G.complexified.one_mem) A (fun _ _ ↦ hB _) μ 0 hm₀ hm₁ (h := 0) (by positivity)
    (by simpa using hsmall)
    (fun ν _ y _ ↦ by simp [hs, hs2, ntr, plaq_eq])
    (fun ν hν y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := hofs ν y hy
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hA' ν hν w hw
      obtain ⟨b₁, b₂, b₃, b₄⟩ := h₀' ν hν w hw
      rw [hstep, hstep, a₁, a₂, a₃, a₄]
      exact ⟨b₁, b₄, b₂, b₃⟩)
    (fun _ _ _ _ Z ↦ ⟨hTr Z, hTr Z⟩)
    (fun _ _ Z ↦ by simpa [Config.val] using hTr Z)
    (fun ν hν y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := hofs ν y hy
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hA' ν hν w hw
      exact ⟨hD a₂ a₄ ((h₁' ν hν).2 w hw).1, hD a₃ a₁ ((h₁' ν hν).2 w hw).2⟩)
    (fun ν hν ↦ by
      obtain ⟨w, hw, e⟩ := hofs ν (0 - unit 3 ν) (by simp)
      have a₀ := (hA' ν hν _ (.inl rfl)).1
      have a₁ := (hA' ν hν _ (.inr rfl)).1
      have e' : (0 : Site 3) - unit 3 ν = ofs 0 (Pi.single ν (-1)) := by
        have := ofs_add_single (0 : Site 3) 0 ν (-1)
        rw [zero_add, ofs_zero, neg_one_smul] at this
        rw [this, sub_eq_add_neg]
      rw [e']
      refine hD ?_ a₁ (h₁' ν hν).1
      rwa [← Pi.single_add, neg_add_cancel, Pi.single_zero])
  simpa using h

/-! ### Affine data -/

/-- **The affine data `B(κ, w) = g_κ + Σ_λ w_λ G_{λκ}`** at the integer offsets `w` (Supplement
`S-lem:two-lattice-current` (iii), Step 1). -/
def affineOffsets (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat) (b : Fin 4 × (Fin 4 → ℤ)) : Mat :=
  g b.1 + ∑ l, (b.2 l : ℂ) • H l b.1

@[simp]
theorem affineOffsets_zero (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat) (κ : Fin 4) :
    affineOffsets g H (κ, 0) = g κ := by
  simp [affineOffsets]

/-- The differences of the affine data are the `G_{κλ}`. -/
@[simp]
theorem offsetDiff_affineOffsets (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat) (κ l : Fin 4)
    (w : Fin 4 → ℤ) : offsetDiff (affineOffsets g H) κ l w = H κ l := by
  simp only [offsetDiff, affineOffsets, Pi.add_apply, Int.cast_add, add_smul, sum_add_distrib]
  have e : ∑ j, (((Pi.single κ 1 : Fin 4 → ℤ) j : ℤ) : ℂ) • H j l = H κ l := by
    rw [Finset.sum_eq_single_of_mem κ (mem_univ _) fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]]
    simp
  rw [e]
  abel

include hG in
theorem affineOffsets_mem_lieC {g : Fin 4 → Mat} {H : Fin 4 → Fin 4 → Mat}
    (hg : ∀ κ, g κ ∈ G.lieC) (hH : ∀ κ l, H κ l ∈ G.lieC) (b : Fin 4 × (Fin 4 → ℤ)) :
    affineOffsets g H b ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).add_mem (hg _)
    ((GaugeGroup.lieCSubmodule hG).sum_mem fun _ _ ↦
      (GaugeGroup.lieCSubmodule hG).smul_mem _ (hH _ _))

/-- `‖B‖ ≤ |g| + 2|G|` on the star, for the affine data `B` of `(g, G)`. -/
theorem norm_affineOffsets_le {g : Fin 4 → Mat} {H : Fin 4 → Fin 4 → Mat} {r s : ℝ}
    (hg : ∀ κ, ‖g κ‖ ≤ r) (hH : ∀ κ l, ‖H κ l‖ ≤ s) {μ : Fin 4} {b : Fin 4 × (Fin 4 → ℤ)}
    (hb : b ∈ currentStar μ) : ‖affineOffsets g H b‖ ≤ r + 2 * s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (hH 0 0)
  refine norm_add_le_of_le (hg _) ((norm_sum_le _ _).trans ?_)
  calc ∑ l, ‖(b.2 l : ℂ) • H l b.1‖ ≤ ∑ l, (|b.2 l| : ℤ) * s := sum_le_sum fun l _ ↦ by
        rw [norm_smul, Complex.norm_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (hH _ _) (abs_nonneg _)
    _ = ((∑ l, |b.2 l| : ℤ) : ℝ) * s := by rw [Int.cast_sum, sum_mul]
    _ ≤ 2 * s := mul_le_mul_of_nonneg_right
        (by exact_mod_cast sum_abs_le_two_of_mem_currentStar b hb) hs

/-- **The function `Φ_μ(g, G) = φ_μ((g_κ + Σ_λ w_λ G_{λκ})_{(κ, w)})`** of the affine data with
values in `𝔤^c` (Supplement `S-lem:two-lattice-current` (iii), Step 1). -/
def affineCurrentRemainder (μ : Fin 4)
    (p : (Fin 4 → GaugeGroup.lieCSubmodule hG) × (Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG)) :
    Mat :=
  unitCurrentRemainder hG μ (affineOffsets (fun κ ↦ p.1 κ) fun κ l ↦ p.2 κ l)

/-- **`Φ_μ` is holomorphic**, everywhere. -/
theorem analyticOnNhd_affineCurrentRemainder (μ : Fin 4) :
    AnalyticOnNhd ℂ (affineCurrentRemainder hG μ) Set.univ := fun p _ ↦ by
  refine analyticAt_unitCurrentRemainder hG (fun b ↦ ?_) μ
  have h₁ (κ : Fin 4) : AnalyticAt ℂ (fun p : (Fin 4 → GaugeGroup.lieCSubmodule hG) ×
      (Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG) ↦ (p.1 κ : Mat)) p :=
    ((GaugeGroup.lieCSubmodule hG).subtypeL.analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ GaugeGroup.lieCSubmodule hG)
        κ).analyticAt _).comp analyticAt_fst)
  have h₂ (κ l : Fin 4) : AnalyticAt ℂ (fun p : (Fin 4 → GaugeGroup.lieCSubmodule hG) ×
      (Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG) ↦ (p.2 κ l : Mat)) p :=
    ((GaugeGroup.lieCSubmodule hG).subtypeL.analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ GaugeGroup.lieCSubmodule hG)
        l).analyticAt _).comp (((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 4 ↦ Fin 4 → GaugeGroup.lieCSubmodule hG) κ).analyticAt _).comp
            analyticAt_snd))
  exact (h₁ _).add (Finset.analyticAt_fun_sum _ fun l _ ↦ (h₂ l _).fun_const_smul)

/-- **The bound of `Φ_μ`** (Supplement `S-lem:two-lattice-current` (iii), Step 1):
`‖Φ_μ(g, G)‖ ≤ 512N((|g| + 3|G|)|G| + (|g| + 2|G|)³)` for `|g| + 2|G| ≤ c₆ = (48√N)⁻¹`. -/
theorem norm_affineCurrentRemainder_le [NeZero N] (μ : Fin 4)
    (p : (Fin 4 → GaugeGroup.lieCSubmodule hG) × (Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG))
    (hp : ‖p.1‖ + 2 * ‖p.2‖ ≤ 1 / (48 * Real.sqrt N)) :
    ‖affineCurrentRemainder hG μ p‖ ≤
      512 * N * ((‖p.1‖ + 3 * ‖p.2‖) * ‖p.2‖ + (‖p.1‖ + 2 * ‖p.2‖) ^ 3) := by
  have hH (κ l : Fin 4) : ‖(p.2 κ l : Mat)‖ ≤ ‖p.2‖ :=
    (norm_le_pi_norm (p.2 κ) l).trans (norm_le_pi_norm p.2 κ)
  have h := norm_unitCurrentRemainder_le hG (μ := μ) (m₁ := ‖p.2‖)
    (affineOffsets_mem_lieC hG (fun κ ↦ (p.1 κ).2) fun κ l ↦ (p.2 κ l).2)
    (fun b hb ↦ norm_affineOffsets_le (fun κ ↦ norm_le_pi_norm p.1 κ) hH hb)
    (fun d _ ↦ by rw [offsetDiff_affineOffsets]; exact hH _ _) hp
  refine h.trans_eq ?_
  ring

/-- **`Φ_μ` is bounded by `S_Φ = C₈ c₆²` on `|g| + 2|G| ≤ c₆`** (Supplement
`S-lem:two-lattice-current` (iii), Step 1), with `C₈ = 512N` and `c₆ = (48√N)⁻¹`. -/
theorem norm_affineCurrentRemainder_le_const [NeZero N] (μ : Fin 4)
    (p : (Fin 4 → GaugeGroup.lieCSubmodule hG) × (Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG))
    (hp : ‖p.1‖ + 2 * ‖p.2‖ ≤ 1 / (48 * Real.sqrt N)) :
    ‖affineCurrentRemainder hG μ p‖ ≤ 512 * N * (1 / (48 * Real.sqrt N)) ^ 2 := by
  refine (norm_affineCurrentRemainder_le hG μ p hp).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hc : 1 / (48 * Real.sqrt N) ≤ 1 / 48 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  set c := 1 / (48 * Real.sqrt N)
  have hg := norm_nonneg p.1
  have hH := norm_nonneg p.2
  set r := ‖p.1‖ + 2 * ‖p.2‖
  have hr : 0 ≤ r := by positivity
  calc (‖p.1‖ + 3 * ‖p.2‖) * ‖p.2‖ + r ^ 3 ≤ (3 / 2 * r) * (r / 2) + r ^ 2 * (1 / 48) := by
        rw [pow_succ r 2]
        gcongr <;> linarith
    _ ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    _ ≤ c ^ 2 := by gcongr

/-- **`Φ_μ(s g, s² G) = O(|s|³)`** (Supplement `S-lem:two-lattice-current` (iii), Step 1), so that
the parts of the weights `0`, `1`, `2` of `Φ_μ` vanish. -/
theorem affineCurrentRemainder_smul_isBigO [NeZero N] (μ : Fin 4)
    (g : Fin 4 → GaugeGroup.lieCSubmodule hG) (H : Fin 4 → Fin 4 → GaugeGroup.lieCSubmodule hG) :
    (fun s : ℂ ↦ affineCurrentRemainder hG μ (s • g, s ^ 2 • H)) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
  have hc : 0 < 1 / (48 * Real.sqrt N) := by
    have := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N) : (0 : ℝ) < N)
    positivity
  have hn₁ (s : ℂ) : ‖s • g‖ = ‖s‖ * ‖g‖ := norm_smul s g
  have hn₂ (s : ℂ) : ‖s ^ 2 • H‖ = ‖s‖ ^ 2 * ‖H‖ := by rw [norm_smul, norm_pow]
  have hsmall : ∀ᶠ s : ℂ in 𝓝 0,
      ‖s‖ * ‖g‖ + 2 * (‖s‖ ^ 2 * ‖H‖) < 1 / (48 * Real.sqrt N) :=
    ((by fun_prop : Continuous fun s : ℂ ↦ ‖s‖ * ‖g‖ + 2 * (‖s‖ ^ 2 * ‖H‖)).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds hc)
  refine IsBigO.of_bound (512 * N * ((‖g‖ + 3 * ‖H‖) * ‖H‖ + (‖g‖ + 2 * ‖H‖) ^ 3)) ?_
  filter_upwards [hsmall, Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs hs1
  have h := norm_affineCurrentRemainder_le hG μ (s • g, s ^ 2 • H) (by rw [hn₁, hn₂]; exact hs.le)
  rw [hn₁, hn₂] at h
  rw [norm_pow, norm_norm]
  refine h.trans ?_
  have h2 : ‖s‖ ^ 2 ≤ ‖s‖ := by
    simpa using pow_le_pow_of_le_one (norm_nonneg s) (mem_ball_zero_iff.1 hs1).le one_le_two
  have h3 : ‖s‖ * ‖g‖ + 2 * (‖s‖ ^ 2 * ‖H‖) ≤ ‖s‖ * (‖g‖ + 2 * ‖H‖) := by
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg H)]
  have h4 : ‖s‖ * ‖g‖ + 3 * (‖s‖ ^ 2 * ‖H‖) ≤ ‖s‖ * (‖g‖ + 3 * ‖H‖) := by
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg H)]
  calc 512 * N * ((‖s‖ * ‖g‖ + 3 * (‖s‖ ^ 2 * ‖H‖)) * (‖s‖ ^ 2 * ‖H‖) +
        (‖s‖ * ‖g‖ + 2 * (‖s‖ ^ 2 * ‖H‖)) ^ 3)
      ≤ 512 * N * (‖s‖ * (‖g‖ + 3 * ‖H‖) * (‖s‖ ^ 2 * ‖H‖) +
        (‖s‖ * (‖g‖ + 2 * ‖H‖)) ^ 3) := by gcongr
    _ = 512 * N * ((‖g‖ + 3 * ‖H‖) * ‖H‖ + (‖g‖ + 2 * ‖H‖) ^ 3) * ‖s‖ ^ 3 := by ring

end CoreLean.WilsonLoop
