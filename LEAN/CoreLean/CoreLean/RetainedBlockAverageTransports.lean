module

public import CoreLean.RelativeAverageLevelsG
public import CoreLean.WalkTransports

@[expose] public section

/-! The concrete statement of the transports of the block averages. -/

namespace CoreLean.RelativeAverage

open LatticePaths LatticeKappa BlockPaths RegularAverages BoxGeometry
  MultiscaleAverages SequenceOperators SFBounds AxialStraightLattice
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : GLN => LogM (W : Mat)

/-- The order-`n` block of the top site with integral coordinates `c`. -/
def retainedAverageBlock (h m k n : ℕ) (c : Fin 4 → ℤ) : Set (Site (nn h m k 0)) :=
  boxR (LevelsBridge.baseOf h m k c n 0) (fun _ => -Hw h n 0) (fun _ => Hw h n 0)

/-- The actual composite transport from the fine point with offsets `p`
to the centre with top coordinates `c`. The digit tuple indexes the
points of the fine block. -/
def retainedAverageTransport (h m k n : ℕ) (c : Fin 4 → ℤ)
    (V : Config N (nn h m k 0)) (p : Fin n → Pts h) : GLN :=
  WB h (nn h m k) (LevelsBridge.baseOf h m k c n)
    (Mpow h m k (fun _ => True) logM V) n 0 p

/-- The reference transport using the gauge-group averages. -/
def retainedAverageGaugeTransport (G : GaugeGroup N) (h m k n : ℕ) (c : Fin 4 → ℤ)
    (U : Config N (nn h m k 0)) (p : Fin n → Pts h) : GLN :=
  WB h (nn h m k) (LevelsBridge.baseOf h m k c n) (VBchain h m k G U) n 0 p

/-- The identity, the two norm bounds, and the real comparison at a
single concrete block. The fine spacing is absorbed in `A'`; the
spacing ratio is `(2*h+1)⁻ⁿ`. -/
def RetainedBlockAverageTransportClaims (G : GaugeGroup N)
    (h m k n : ℕ) (c : Fin 4 → ℤ) (U : Config N (nn h m k 0))
    (A' : Form1 N (nn h m k 0)) (C₁ C₃ α₁ : ℝ) : Prop :=
  let base := LevelsBridge.baseOf h m k c n
  let V := AverageHolo.moveC U A'
  let W := retainedAverageTransport h m k n c V
  let W₀ := retainedAverageGaugeTransport G h m k n c U
  (∀ lam : Form0 N (nn h m k 0),
    Qpcomp h m k (fun _ => True) logM V n lam (base n) =
      ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) ^ n •
        ∑ p : Fin n → Pts h, Ad (W p) (lam (img h (base 0) 0 (ptB h n 0 p)))) ∧
  ∀ p : Fin n → Pts h, W p ∈ G.complexified ∧ W₀ p ∈ G.carrier ∧
    ∀ Z : Mat,
      ‖Ad (W p) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (W p)⁻¹ Z‖ ≤ 2 * ‖Z‖ ∧
      hs (Ad (W p) Z) ≤ 2 * Real.sqrt N * hs Z ∧
      hs (Ad (W p)⁻¹ Z) ≤ 2 * Real.sqrt N * hs Z ∧
      ‖Ad (W p) Z - Ad (W₀ p) Z‖ ≤ 2 * ((2 * h + 1 : ℕ) : ℝ)^4 * C₁ * C₃ * α₁ * ‖Z‖

/-- The local block-average transport theorem. The scales start at the
given initial lattice, and `n` is the difference of the top and initial
orders. All smallness hypotheses refer to the single top block. -/
def RetainedBlockAverageTransportsTheorem (G : GaugeGroup N) (h : ℕ) : Prop :=
  ∃ c₄ C₁ C₃ : ℝ, 0 < c₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₃ ∧
    ∀ (m k n : ℕ), 0 < n → n ≤ k → (∀ l, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)), IsGField G U →
    ∀ (A' : Form1 N (nn h m k 0)) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c₄ → 0 ≤ α₁ → α₁ ≤ c₄ →
      let B := retainedAverageBlock h m k n c
      (∀ μ ν x, PlaqIn B μ ν x →
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α₀ / (((2 * h + 1 : ℕ) : ℝ) ^ n)^2) →
      (∀ μ x, x ∈ B → x + CoreLean.unit (nn h m k 0) μ ∈ B →
        A' μ x ∈ G.lieC ∧ ‖A' μ x‖ ≤ α₁ / (((2 * h + 1 : ℕ) : ℝ) ^ n)) →
      RetainedBlockAverageTransportClaims G h m k n c U A' C₁ C₃ α₁
-- Instantiate the level recursion on the dependent family of fine tori.
/-- The composite formula for the actual one-step averages at the chosen top site. -/
theorem retained_Qpcomp_eq_transport_sum (h m k n : ℕ) (hn : n ≤ k) (c : Fin 4 → ℤ)
    (V : Config N (nn h m k 0)) (lam : Form0 N (nn h m k 0)) :
    let base := LevelsBridge.baseOf h m k c n
    Qpcomp h m k (fun _ => True) logM V n lam (base n) =
      ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) ^ n • ∑ p : Fin n → Pts h,
        Ad (retainedAverageTransport h m k n c V p) (lam (img h (base 0) 0 (ptB h n 0 p))) := by
  intro base
  let levels := Mpow h m k (fun _ => True) logM V
  let f (l : ℕ) := Qpcomp h m k (fun _ => True) logM V l lam
  have hStep : ∀ l, l < n → ∀ x, Lat (Lz h) (l + 1) x → Rg h n 0 (l + 1) x →
      f (l + 1) (img h (base (l + 1)) (l + 1) x) = blockAvg (levels l) (f l) (img h (base l) l x) h := by
    intro l hl x hx _
    have hlk := hl.trans_le hn
    have hup := LevelsBridge.up_img h m k base l hlk (LevelsBridge.base_up h m k c n l hl hlk) x hx
    simp only [f, Qpcomp_succ, LinearMap.comp_apply, QpStep_apply, hup]
    rfl
  have hTop : Rg h n 0 n 0 := by
    have hH : Hw h n n = 0 := by simp [Hw]
    have hPow := pow_nonneg (Lz_pos h).le n
    intro σ
    simp only [Pi.zero_apply, hH, neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
  have hFormula := block_composite h n 0 (nn h m k) base levels f hStep n le_rfl 0
    (fun σ => dvd_zero _) hTop
  have hCentre : img h (base n) n 0 = base n := by
    funext σ
    simp [img, LatticePaths.ofs, qt]
  rw [hCentre] at hFormula
  exact hFormula

end

end CoreLean.RelativeAverage
