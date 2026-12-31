module

public import CoreLean.WilsonLoop.Proof.LevelThreshold
public import CoreLean.WilsonLoop.Proof.StoppingIndex

/-!
# The parameters of the construction which enter the statement

Two of the data of an `RGConstruction` are given in [WL] by explicit formulas in a few
constants of the construction: the stopping index `j_q` (`def:stopping-index`) and the level
threshold `q_♯` (`eq:level-threshold`).  This file collects these constants and builds the
`RGConstruction` whose stopping index and level threshold are the ones of [WL], for given
running couplings and step coefficients.

## Main definitions

* `CoreLean.WilsonLoop.StoppingCouplingBound`: a positive nonincreasing bound `γ_♯(c)` on the
  coupling of the stopping scale, with the pointwise order, minimum and maximum, and the constant
  bounds `StoppingCouplingBound.const`; `StoppingCouplingBound.exists_forall_of_eventually_nhdsGT`
  makes one from a condition which holds at small couplings.
* `CoreLean.WilsonLoop.Parameters`: the constants `M = L^m`, `r`, `b ≤ b'`, `C_W`, `γ₀`, and
  the bound `γ_♯` on the coupling of the stopping scale.
* `CoreLean.WilsonLoop.Parameters.constants`: the constants of Theorem 1.5.
* `CoreLean.WilsonLoop.Parameters.rgConstruction`: the `RGConstruction` with these constants,
  the stopping index of [WL] `def:stopping-index`, and given couplings and step coefficients.

## Main results

* `CoreLean.WilsonLoop.Parameters.stoppingCoupling_le`: `γ_q ≤ γ_♯(c)` for `q ≥ q_♯(c, ḡ)`, in
  the form `γ_♯(c)⁻² ≤ ḡ⁻² + b j_q - C_W` ([WL] `eq:stopping-coupling`,
  `eq:level-threshold-consequence`).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **A bound `γ_♯(c)` on the coupling of the stopping scale** ([WL] `sec:cauchy-proof`, before
`eq:level-threshold`): a function of the constant `c ≥ 0` of an ensemble which is positive and
nonincreasing.  [WL] takes for `γ_♯(c)` the least of the requirements of the second kind in the
proof of `thm:main`, "a nonincreasing function of `c` which depends only on the constants of the
construction and on `Λ_*`": it is a threshold derived from these constants, not one of them.  With
the constants of the construction it determines the level threshold `q_♯` of `eq:level-threshold`
(`ConstructionConstants.toParameters`). -/
structure StoppingCouplingBound where
  /-- The bound `γ_♯(c)`. -/
  toFun : ℝ → ℝ
  /-- `γ_♯(c) > 0` for `c ≥ 0`. -/
  pos' : ∀ c, 0 ≤ c → 0 < toFun c
  /-- `γ_♯` is nonincreasing on `c ≥ 0`. -/
  antitoneOn' : AntitoneOn toFun (Set.Ici 0)

namespace StoppingCouplingBound

instance : FunLike StoppingCouplingBound ℝ ℝ where
  coe := toFun
  coe_injective γs γs' h := by
    obtain ⟨f, _, _⟩ := γs
    obtain ⟨f', _, _⟩ := γs'
    obtain rfl : f = f' := h
    rfl

variable (γs : StoppingCouplingBound)

@[simp]
theorem toFun_eq_coe : γs.toFun = ⇑γs :=
  rfl

@[simp]
theorem coe_mk (f : ℝ → ℝ) (hpos : ∀ c, 0 ≤ c → 0 < f c) (hanti : AntitoneOn f (Set.Ici 0)) :
    ⇑(⟨f, hpos, hanti⟩ : StoppingCouplingBound) = f :=
  rfl

@[ext]
theorem ext {γs γs' : StoppingCouplingBound} (h : ∀ c, γs c = γs' c) : γs = γs' :=
  DFunLike.ext _ _ h

/-- `γ_♯(c) > 0` for `c ≥ 0`. -/
theorem pos {c : ℝ} (hc : 0 ≤ c) : 0 < γs c :=
  γs.pos' c hc

/-- `γ_♯` is nonincreasing on `c ≥ 0`. -/
theorem antitoneOn : AntitoneOn γs (Set.Ici 0) :=
  γs.antitoneOn'

/-- The constant bound `γ_♯(c) = a` for a number `a > 0`. -/
def const (a : ℝ) (ha : 0 < a) : StoppingCouplingBound :=
  ⟨fun _ ↦ a, fun _ _ ↦ ha, antitoneOn_const⟩

@[simp]
theorem const_apply (a : ℝ) (ha : 0 < a) (c : ℝ) : const a ha c = a :=
  rfl

/-- `γ_♯(c') ≤ γ_♯(c)` for `0 ≤ c ≤ c'`. -/
theorem anti {c c' : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c') : γs c' ≤ γs c :=
  γs.antitoneOn hc (Set.mem_Ici.2 (hc.trans hcc')) hcc'

/-! ### The pointwise order

The requirements which [WL] collects in `γ_♯` are upper bounds on the coupling `γ_q` of the stopping
scale (`sec:cauchy-proof`), so every bound below one which meets them meets them too, and the least
of two bounds meets the requirements of both.  The bounds are ordered pointwise, and form a lattice
with the pointwise minimum and maximum. -/

/-- The pointwise minimum of two bounds on the coupling of the stopping scale is one. -/
instance : Min StoppingCouplingBound where
  min γs γs' :=
    ⟨fun c ↦ min (γs c) (γs' c), fun _ hc ↦ lt_min (γs.pos hc) (γs'.pos hc),
      fun _ hc _ hc' h ↦ min_le_min (γs.antitoneOn hc hc' h) (γs'.antitoneOn hc hc' h)⟩

/-- The pointwise maximum of two bounds on the coupling of the stopping scale is one. -/
instance : Max StoppingCouplingBound where
  max γs γs' :=
    ⟨fun c ↦ max (γs c) (γs' c), fun _ hc ↦ lt_max_of_lt_left (γs.pos hc),
      fun _ hc _ hc' h ↦ max_le_max (γs.antitoneOn hc hc' h) (γs'.antitoneOn hc hc' h)⟩

/-- The bounds on the coupling of the stopping scale are ordered pointwise. -/
instance : PartialOrder StoppingCouplingBound :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- The bounds on the coupling of the stopping scale form a lattice, with the pointwise minimum
and maximum. -/
instance : Lattice StoppingCouplingBound :=
  DFunLike.coe_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem le_def {γs γs' : StoppingCouplingBound} : γs ≤ γs' ↔ ∀ c, γs c ≤ γs' c :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_le_coe {γs γs' : StoppingCouplingBound} : (⇑γs : ℝ → ℝ) ≤ ⇑γs' ↔ γs ≤ γs' :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_inf (γs γs' : StoppingCouplingBound) : ⇑(γs ⊓ γs') = ⇑γs ⊓ ⇑γs' :=
  rfl

@[simp, norm_cast]
theorem coe_sup (γs γs' : StoppingCouplingBound) : ⇑(γs ⊔ γs') = ⇑γs ⊔ ⇑γs' :=
  rfl

theorem inf_apply (γs γs' : StoppingCouplingBound) (c : ℝ) : (γs ⊓ γs') c = γs c ⊓ γs' c :=
  rfl

theorem sup_apply (γs γs' : StoppingCouplingBound) (c : ℝ) : (γs ⊔ γs') c = γs c ⊔ γs' c :=
  rfl

/-! ### A bound from a condition at small couplings -/

open Filter Topology in
/-- **A bound below which a condition holds** ([WL] `sec:cauchy-proof`: the requirements of the
second kind "hold for `γ_q` small, depending on `c`"): for a condition `p c g` on the couplings
`g > 0` which holds at all small couplings for every `c ≥ 0`, and which weakens as `c` decreases,
there is a bound `γ_♯` such that `p c g` holds at every `c ≥ 0` and every `0 < g ≤ γ_♯(c)`.
The bound at `c` is the least of the thresholds of the integers up to `⌈c⌉`, hence nonincreasing. -/
theorem exists_forall_of_eventually_nhdsGT {p : ℝ → ℝ → Prop}
    (hanti : ∀ c c', 0 ≤ c → c ≤ c' → ∀ g, 0 < g → p c' g → p c g)
    (hev : ∀ c, 0 ≤ c → ∀ᶠ g in 𝓝[>] 0, p c g) :
    ∃ γs : StoppingCouplingBound, ∀ c, 0 ≤ c → ∀ g, 0 < g → g ≤ γs c → p c g := by
  have hδ (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ g, 0 < g → g ≤ δ → p n g := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev n n.cast_nonneg)
    exact ⟨u / 2, half_pos hu, fun g hg hgδ ↦ hsub ⟨hg, by linarith⟩⟩
  choose δ hδpos hδ using hδ
  set f : ℝ → ℝ := fun c ↦ (Finset.range (⌈c⌉₊ + 1)).inf' Finset.nonempty_range_add_one δ
  refine ⟨⟨f, fun c _ ↦ (Finset.lt_inf'_iff _).2 fun n _ ↦ hδpos n, fun c _ c' _ hcc' ↦
    Finset.inf'_mono _ (Finset.range_subset_range.2 (by gcongr)) _⟩,
    fun c hc g hg hgc ↦ hanti c _ hc (Nat.le_ceil c) g hg (hδ _ g hg (hgc.trans ?_))⟩
  exact Finset.inf'_le _ (Finset.self_mem_range_succ _)

end StoppingCouplingBound

/-- The constants of the construction of [WL] which enter the statement of Theorem 1.5, for the
blocking factor `L`: those of the stopping index, the constant `b` of the lower bound of the
window, the bound `γ₀` on the coupling, and the bound `γ_♯(c)` on the coupling `γ_q` of the
stopping scale which collects the requirements on the representations ([WL] `sec:cauchy-proof`,
before `eq:level-threshold`).

The bound `γ_♯` is held by the three fields `γsharp`, `γsharp_pos`, `γsharp_anti`, bundled by
`Parameters.stoppingCouplingBound`.  The structure enters the statement of the main theorem, so
their replacement by one field of type `StoppingCouplingBound` is left to a change of its own. -/
structure Parameters (L : ℕ) extends StoppingData L where
  /-- The bound `γ₀` on the coupling `ḡ`. -/
  γ₀ : ℝ
  /-- The constant `b` of the lower bound of the window. -/
  b : ℝ
  /-- The bound `γ_♯(c)` on the coupling of the stopping scale. -/
  γsharp : ℝ → ℝ
  /-- `γ₀ > 0`. -/
  γ₀_pos : 0 < γ₀
  /-- `γ₀ ≤ 1`. -/
  γ₀_le_one : γ₀ ≤ 1
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- `b ≤ b'`. -/
  b_le : b ≤ b'
  /-- `γ_♯(c) > 0`. -/
  γsharp_pos : ∀ c, 0 ≤ c → 0 < γsharp c
  /-- `γ_♯` is nonincreasing. -/
  γsharp_anti : ∀ c c', 0 ≤ c → c ≤ c' → γsharp c' ≤ γsharp c

namespace Parameters

variable {L : ℕ} (P : Parameters L)

/-- The bound `γ_♯` of the parameters, bundled. -/
def stoppingCouplingBound : StoppingCouplingBound :=
  ⟨P.γsharp, P.γsharp_pos, fun _ hc _ _ hcc' ↦ P.γsharp_anti _ _ hc hcc'⟩

@[simp]
theorem coe_stoppingCouplingBound : ⇑P.stoppingCouplingBound = P.γsharp :=
  rfl

/-- The constants of [WL] Theorem 1.5, with the level threshold of `eq:level-threshold`. -/
def constants : Constants :=
  Constants.ofThreshold P.γ₀ P.b P.b' P.CW P.γsharp P.γ₀_pos P.b_pos P.b_le P.CW_nonneg
    P.γsharp_pos P.γsharp_anti

/-- The RG construction with the constants `P`, the stopping index of [WL]
`def:stopping-index`, and the given running couplings and step coefficients. -/
def rgConstruction {N : ℕ} (G : GaugeGroup N) (runningCoupling : ℕ → ℝ → ℕ → ℝ)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    RGConstruction G L where
  constants := P.constants
  runningCoupling := runningCoupling
  stoppingIndex := P.toStoppingData.stoppingIndex
  level_le_stoppingIndex _ q hg hg' :=
    StoppingData.level_le_stoppingIndex hg (hg'.trans P.γ₀_le_one) q
  stepMass := stepMass
  stepCorner := stepCorner

/-- The coupling of the stopping scale satisfies `γ_q ≤ γ_♯(c)` at every level
`q ≥ q_♯(c, ḡ)`: with `γ_q = (ḡ⁻² + b j_q - C_W)^{-1/2}` of [WL] `eq:stopping-coupling`,
`γ_♯(c)⁻² ≤ ḡ⁻² + b j_q - C_W` ([WL] `eq:stopping-coupling-bound`,
`eq:level-threshold-consequence`). -/
theorem stoppingCoupling_le {c gbar : ℝ} (hg : 0 < gbar) (hg' : gbar ≤ P.γ₀) {q : ℕ}
    (hq : P.constants.qsharp c gbar ≤ q) :
    (P.γsharp c) ^ (-2 : ℤ) ≤
      gbar ^ (-2 : ℤ) + P.b * P.toStoppingData.stoppingIndex gbar q - P.CW := by
  have h1 := le_of_levelThreshold_le P.b_pos hq
  have h2 : (q : ℝ) ≤ P.toStoppingData.stoppingIndex gbar q := by
    exact_mod_cast StoppingData.level_le_stoppingIndex hg (hg'.trans P.γ₀_le_one) q
  have := mul_le_mul_of_nonneg_left h2 P.b_pos.le
  linarith

end Parameters

end WilsonLoop

end CoreLean
