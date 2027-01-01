module

public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.IncrementFormTransport
public import CoreLean.WilsonLoop.Core.PlaquetteIncrement
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# The increment of the blocking artefact: the forms of the two lattices

The proof of Supplement, `lem:artefact-increment`, compares the change of the action of the
configuration `V` of the fine lattice `T^{(-1)}` of run B, moved by a regular form `ξ`, with the
change of the action of its average `Ũ = M(V)` on `T^{(0)}`, moved by the field
`Y = Y_V(ξ) = Q₁ξ + r₁(ξ)` of `eq:moved-average-field`.  By `eq:plaquette-increment`
(`exists_norm_actionTerm_expMul_sub_le`) the change of a plaquette is, up to `O(ϱ³(a/a_m)⁵)`, the
square of the `2`-form `𝔎` of the plaquette plus its pairing with the curvature.  The forms `𝔎^A`
of `(Ũ, Y)` on `T^{(0)}` and `𝔎^B` of `(V, ξ)` on `T^{(-1)}` agree, after the transport along the
axial paths `τ_z` of `lem:average-curvature`, up to `C ϱ (a₀/a_m)^β` (`eq:increment-forms`).

This file proves `eq:increment-forms` and the comparison of the squares of the forms of a
pair `p ↦ p'` from it, the step "The squares" of the proof.

## Main statements

* `CoreLean.MultiscaleAverages.exists_norm_incrementForm_sub_le`: Supplement, `eq:increment-forms`
  (from the comparisons of `Core/IncrementFormTransport.lean`).
* `CoreLean.WilsonLoop.sq_mul_abs_hs_sq_sub_hs_sq_le`: the squares of two forms, given that they
  are close after a transport by `G` (the closeness is a hypothesis).

## Implementation notes

* **The lattices.**  Run B's finest lattice `T^{(-1)}` is `nn h m (k + 1) 0` with the spacing
  `a = a₋₁`, run A's `T^{(0)}` is `nn h m k 0 = nn h m (k + 1) 1` with the spacing `a₀ = L a`,
  `L = 2h + 1` (`nn_succ_succ`); a site `y` of the latter has the corner `up h m (k + 1) 0 y`
  on the former.  The unit is `t = a_m ≥ a₀`.
* **The region.**  The source has `V`, `ξ` on the bonds within `4a₀` of the cube of the weight,
  and `Y` on the bonds of `T^{(0)}` within `4a₀` of it; a bond or plaquette lies there when all
  its corners do (Core, `def:bonds`).  The proof of `eq:increment-forms` reads, for one plaquette
  `p'`, the plaquettes, bonds and differences of `V`, `ξ` at base sites in the box `Δ(p')`, whose
  offsets from the corner `y₀` are at most `3h + 1 = L + h`, and the values of `Y` and of `∇_Ũ Y`
  at the corner `y`.  The hypotheses are stated at the base sites within the `ℓ^∞`-distance `2L`
  of `y₀`, and for `Y` at `y` only.  The sums of `lem:artefact-increment` need the comparison only
  for the `p'` whose site `y₀` lies in the cube (split `ζ(y)(A - B) + (ζ(y) - ζ(z)) B`).
  The direct fine plaquette and difference tests then read corners within `2L + 2 ≤ 4L` fine
  spacings of the cube. Every shortest path between two sites within `2L` of `y₀` stays within
  `4L` of `y₀` (on a torus of side `≤ 8L` the ball is all of it). Computing the shifted coarse
  field can reach farther than `2L + 2`. In `D_{Ũ,κ} Y_κ(y)`, the bond starting at `y + eκ`
  has its far block centred at `y₀ + 2L eκ`. Both ends of every fine bond used for these
  averages lie within `2L + h ≤ 4L`, so the source supplies the data for all three tests.
* **The average** is the holomorphic one of `MovedAverageAt`, which agrees with the block average
  on small fields (`Core/MultiscaleBridge.lean`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:artefact-increment` and its proof,
  `eq:increment-forms`, `eq:plaquette-increment`, `lem:average-curvature`, `lem:moved-average`,
  `eq:moved-average-field`.
-/

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {G : GaugeGroup N}

/-- **The squares of the forms of a pair** (Supplement, the proof of `lem:artefact-increment`, "The
squares"): if `t² ‖𝔎‖, t² ‖𝔎'‖ ≤ 4ϱ` and `t² ‖𝔎 - Ad_g 𝔎'‖ ≤ ε` for some `g ∈ G`, then
`t⁴ ||𝔎|² - |𝔎'|²| ≤ 8 ϱ ε`: the norm `|·|` is invariant under the adjoint action of `G`. -/
theorem sq_mul_abs_hs_sq_sub_hs_sq_le [NeZero N] {K K' : Mat} {g : GLN} (hg : g ∈ G.carrier)
    {t ρ ε : ℝ} (hK : t ^ 2 * ‖K‖ ≤ 4 * ρ) (hK' : t ^ 2 * ‖K'‖ ≤ 4 * ρ)
    (hε : t ^ 2 * ‖K - Ad g K'‖ ≤ ε) :
    t ^ 4 * |hs K ^ 2 - hs K' ^ 2| ≤ 8 * ρ * ε := by
  have hN := NeZero.pos N
  rw [← SFBounds.hs_Ad_unitary (G.unitary g hg) K']
  have hs₁ : t ^ 2 * hs K ≤ 4 * ρ :=
    (mul_le_mul_of_nonneg_left (hs_le_opNorm hN K) (sq_nonneg t)).trans hK
  have hs₂ : t ^ 2 * hs (Ad g K') ≤ 4 * ρ := by
    rw [SFBounds.hs_Ad_unitary (G.unitary g hg)]
    exact (mul_le_mul_of_nonneg_left (hs_le_opNorm hN K') (sq_nonneg t)).trans hK'
  have hd : t ^ 2 * hs (K - Ad g K') ≤ ε :=
    (mul_le_mul_of_nonneg_left (hs_le_opNorm hN _) (sq_nonneg t)).trans hε
  have hε0 : 0 ≤ ε := (mul_nonneg (sq_nonneg t) (hs_nonneg _)).trans hd
  calc t ^ 4 * |hs K ^ 2 - hs (Ad g K') ^ 2| ≤
        t ^ 4 * (hs (K - Ad g K') * (hs K + hs (Ad g K'))) := by
        gcongr
        exact abs_hs_sq_sub_hs_sq_le _ _
    _ = (t ^ 2 * hs (K - Ad g K')) * (t ^ 2 * hs K + t ^ 2 * hs (Ad g K')) := by ring
    _ ≤ ε * (4 * ρ + 4 * ρ) := mul_le_mul hd (add_le_add hs₁ hs₂)
      (add_nonneg (mul_nonneg (sq_nonneg t) (hs_nonneg _)) (mul_nonneg (sq_nonneg t) (hs_nonneg _)))
      hε0
    _ = 8 * ρ * ε := by ring

end WilsonLoop

namespace MultiscaleAverages

open WilsonLoop Blocks Transports RegularAverages LatticePaths

local notation "toRunA" => Site.cast (nn_succ_succ _ _ _ 0)

/-- **The forms of the two lattices** (Supplement, `eq:increment-forms`, in the proof of
`lem:artefact-increment`): for every `0 < β < 1` there are numbers `c > 0` and `C`, which depend on
`L = 2h + 1`, `G` and `β` only, with the following property.  Let `V` be a gauge field with values
in `G` on the lattice `T^{(-1)}` of the spacing `a`, `ξ` a `𝔤`-valued form, `a₀ = L a ≤ t` and
`ϱ ≤ c`.  Let `p' = p_{μν}(y)` be a plaquette of `T^{(0)}` with the corner `y₀ = up y` on
`T^{(-1)}`, and suppose that at the sites within the `ℓ^∞`-distance `2L` of `y₀` (the base sites
of the plaquettes and bonds which the proof reads, with room for the forward shifts) the
plaquettes of `V` are at most `ϱ (a/t)²`, `t ‖ξ‖ + t² ‖∇_V ξ‖ ≤ ϱ`, the differences
`D_{V,κ} ξ_λ` are Hölder continuous of the exponent `β` with the constant `ϱ` in the unit `t` along
every shortest path, and that at `y` itself
`t ‖Y‖ + t² ‖∇_Ũ Y‖ ≤ ϱ`, with `Ũ = M(V)` and `Y = Y_V(ξ)` of `eq:moved-average-field`.  Then for
every parallel plaquette `p = p_{μν}(z)` of `T^{(-1)}` whose first corner `z` lies in the box
`Δ(p')`, with the axial path `τ_z` from `y₀` to `z` of `lem:average-curvature`,
`t² ‖𝔎^A(p') - Ad_{V(τ_z)} 𝔎^B(p)‖ ≤ C ϱ (a₀/t)^β`, where `𝔎^A` is the form `incrementForm` of
`(Ũ, Y)` at the spacing `a₀` and `𝔎^B` that of `(V, ξ)` at the spacing `a`.

The radius `2L + 2` covers the corners of the direct fine plaquette and difference tests.
For the fine bonds entering the shifted values of `Y` in the coarse difference use `2L + h`,
including the far block in the longitudinal direction. Both radii are at most `4L`.

The proof splits `𝔎` into the curl and the commutator.  The curls are compared through
`Q₂ D_V ξ`: `lem:curl-average` with the derivative of the remainder `r₁` (`lem:moved-average`(iii)),
then a telescoping along the axial paths with the Hölder bound along single bonds
(`sq_mul_norm_Q2step_D1_sub_le`).  The commutators are compared through
`Y_μ(y) ≈ Ad_{V(τ_z)} ξ_μ(z)` (`exists_mul_norm_firstMovedField_sub_Ad_uG_le`).  The hypotheses
`G.LieInput` and `ξ ∈ 𝔤` are not needed by the estimate; they are kept for the callers. -/
theorem exists_norm_incrementForm_sub_le [NeZero N] (G : GaugeGroup N) (_hG : G.LieInput)
    (h : ℕ) (hh : 1 ≤ h) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), LatticeKappa.IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → ρ ≤ c →
      ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4),
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z z', dinf z (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        dinf z' (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z'‖ ≤ ρ) →
      (∀ κ κ' x x'' γ, dinf x (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        dinf x'' (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) → IsShortest x x'' γ →
        a * d1 x x'' ≤ t →
        t ^ 2 * ‖Ad (V.hol γ) (Dfw (a : ℂ) V κ (ξ κ') x'') - Dfw (a : ℂ) V κ (ξ κ') x‖ ≤
          ρ * (a * d1 x x'' / t) ^ β) →
      (∀ κ κ', t * ‖firstMovedField V a ξ κ (toRunA y)‖ +
          t ^ 2 * ‖Dfw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
            (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) κ'
            (firstMovedField V a ξ κ) (toRunA y)‖ ≤ ρ) →
      ∀ z ∈ boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν),
        t ^ 2 * ‖incrementForm ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
            (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) (firstMovedField V a ξ)
            μ ν (toRunA y) -
          Ad (uG V (up h m (k + 1) 0 y) h z) (incrementForm (a : ℂ) V ξ μ ν z)‖ ≤
        C * ρ * (((2 * h + 1 : ℕ) : ℝ) * a / t) ^ β := by
  obtain ⟨c₁, C₁, hc₁, hC₁, HD⟩ := exists_sq_mul_norm_D1_firstMovedField_sub_le (N := N) h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, HY⟩ := exists_mul_norm_firstMovedField_sub_Ad_uG_le (N := N) h hh
  refine ⟨min (min c₁ c₂) 1, C₁ + 24 * (2 * h + 1) + 4 * C₂, by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ _ a t ρ ha hat hρc y μ ν hP hξ hH hY z hz
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ 1 := by simpa only [le_min_iff] using hρc
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  set y₀ := up h m (k + 1) 0 y
  set r := ((2 * h + 1 : ℕ) : ℝ) * a / t with hr
  have hL₁ : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have ht : 0 < t := (mul_pos (by positivity) ha).trans_le hat
  have hρ : 0 ≤ ρ := le_trans (by positivity) (hξ 0 0 y₀ y₀ (by simp) (by simp))
  have hr₀ : 0 < r := by positivity
  have hrβ : r ≤ r ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr₀ ((div_le_one ht).2 hat) hβ₁.le
  have haβ : (a / t) ^ β ≤ r ^ β := Real.rpow_le_rpow (by positivity)
    (by rw [hr, mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hL₁) hβ.le
  have hrad : 3 * h + 1 ≤ 2 * (2 * h + 1) := by omega
  -- at `μ = ν` both forms vanish
  rcases eq_or_ne μ ν with rfl | hμν
  · have e {n : ℕ} [NeZero n] (c : ℂ) (U : Config N n) (A : Form1 N n) (x : Site n) :
        incrementForm c U A μ μ x = 0 := by
      simp [incrementForm_apply, D1]
    rw [e, e, BlockAverageTransports.Ad_zero, sub_zero, norm_zero, mul_zero]
    positivity
  have hP' (κ κ' x) (hx : dinf x y₀ ≤ 3 * h + 1) :
      hs (((plaq V κ κ' x : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2 := hP κ κ' x (hx.trans hrad)
  have hξ' (κ κ' x) (hx : dinf x y₀ ≤ 3 * h + 1) :
      t * ‖ξ κ x‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) x‖ ≤ ρ :=
    hξ κ κ' x x (hx.trans hrad) (hx.trans hrad)
  have hzd : dinf z y₀ ≤ 3 * h + 1 :=
    dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD (by omega) hz)
  -- the curls: `lem:curl-average`, `lem:moved-average`(iii) and the Hölder condition along bonds
  have hD := HD hmk V hV.gauge ξ ha hat hρ hρ₁ y hμν hP' hξ'
  have hQ := sq_mul_norm_Q2step_D1_sub_le hn hV.gauge ξ hμν hz (a := a) (t := t) (ρ := ρ) (β := β)
    fun κ κ' l x hx hx' ↦ by
      have hd : d1 x (x + unit _ l) = 1 := d1_site_plus (by omega) ⟨x, l, true⟩
      rw [← le_div_iff₀' (by positivity)]
      refine norm_Ad_sub_le_of_forall_isShortest (by omega) fun γ hγ ↦ ?_
      rw [le_div_iff₀' (by positivity)]
      have := hH κ κ' x (x + unit _ l) γ (hx.trans hrad) (hx'.trans hrad) hγ
        (by rw [hd, Nat.cast_one, mul_one]; exact (le_mul_of_one_le_left ha.le hL₁).trans hat)
      rwa [hd, Nat.cast_one, mul_one] at this
  -- the commutators
  have hYμ := HY hmk V hV.gauge ξ ha hat hρ hρ₂ y hμν hP' hξ' μ (.inl rfl) z hz
  have hYν := HY hmk V hV.gauge ξ ha hat hρ hρ₂ y hμν hP' hξ' ν (.inr rfl) z hz
  have hAd (κ) : t * ‖Ad (uG V y₀ h z) (ξ κ z)‖ ≤ ρ := by
    have hu : ((uG V y₀ h z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      RelativeAverage.hol_unitary' V hV.gauge _
    rw [SupportCont.opNorm_Ad_unitary hu]
    exact le_of_add_le_of_nonneg_left (hξ' κ 0 z hzd) (by positivity)
  have hC := sq_mul_norm_brk_sub_brk_le ht.le
    (le_of_add_le_of_nonneg_left (hY ν 0) (by positivity)) (hAd μ) hYμ hYν
  -- collect
  set u := uG V y₀ h z
  have e : incrementForm ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
        (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) (firstMovedField V a ξ)
        μ ν (toRunA y) - Ad u (incrementForm (a : ℂ) V ξ μ ν z) =
      (D1 ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
          (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V) (firstMovedField V a ξ)
          μ ν (toRunA y) - Q2step h m (k + 1) 0 V (D1 (a : ℂ) V ξ) μ ν y) +
        (Q2step h m (k + 1) 0 V (D1 (a : ℂ) V ξ) μ ν y - Ad u (D1 (a : ℂ) V ξ μ ν z)) +
        I • (brk (firstMovedField V a ξ μ (toRunA y)) (firstMovedField V a ξ ν (toRunA y)) -
          brk (Ad u (ξ μ z)) (Ad u (ξ ν z))) := by
    rw [incrementForm_apply, incrementForm_apply, Ad_add, Ad_smul, Ad_sub, Ad_mul_mul, Ad_mul_mul]
    simp only [brk, smul_sub]
    abel
  rw [e]
  have hI (X : Mat) : ‖I • X‖ = ‖X‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  refine (mul_le_mul_of_nonneg_left norm_add₃_le (sq_nonneg t)).trans ?_
  rw [hI, mul_add, mul_add]
  refine (add_le_add (add_le_add hD hQ) hC).trans ?_
  calc C₁ * ρ ^ 2 * r + 24 * (2 * h + 1) * (ρ * (a / t) ^ β) + 4 * ρ * (C₂ * ρ * r)
    _ ≤ C₁ * ρ * r ^ β + 24 * (2 * h + 1) * (ρ * r ^ β) + 4 * C₂ * ρ * r ^ β := by
        have hρr : ρ * r ≤ r ^ β := (mul_le_of_le_one_left hr₀.le hρ₃).trans hrβ
        have e₁ : C₁ * ρ ^ 2 * r = C₁ * ρ * (ρ * r) := by ring
        have e₂ : 4 * ρ * (C₂ * ρ * r) = 4 * C₂ * ρ * (ρ * r) := by ring
        rw [e₁, e₂]
        gcongr
    _ = (C₁ + 24 * (2 * h + 1) + 4 * C₂) * ρ * r ^ β := by ring

end MultiscaleAverages

end CoreLean
