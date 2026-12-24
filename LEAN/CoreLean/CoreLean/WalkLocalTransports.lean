module

public import CoreLean.RetainedBlockAverageEstimates
public import CoreLean.UnitLocalFieldProof
public import CoreLean.SFAvgBridge
public import CoreLean.SFComponentsFine
public import CoreLean.RetainedUnitCircCone
public import CoreLean.PropagatorsCorCovarianceCone
public import CoreLean.RelativeAverageKernelsCount
public import CoreLean.SFLocality
public import CoreLean.SFConstraintBound

@[expose] public section

/-! # The transports of the block averages at a configuration small on a cube

BALABAN_CORE.tex, `lem:local-units`, proof of (ii): the averages `Q'` and `Q'^*` at the points of `𝐁` near a cube of the
walks are means of transported values, "the transports changing the norm by a factor of at most 2". This is
`lem:block-average-transports` (`retained_block_average_transports`, whose hypotheses refer to the one block) at a
configuration `𝐔 = e^{iB}U₀` small on a set `Q` at the scale `j` (`SmallWith`): the gauge field `U₀` is continued off `Q`
by `v⁻¹e^{iA}v` to a field with values in `G` (`smallWith_gField`), the transports read the configuration on the block
only (`retainedAverageTransport_congr_on_block`), and on a block of the scale `n ≤ j + 1` inside `Q` the plaquettes of the
gauge field are at most `10αL²(a₀/a_n)²` (`smallWith_plaq`) and `‖B‖ ≤ Lα₁a₀/a_n`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocalTransports

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths LatticeKappa RelativeAverage RegularAverages
  AxialStraightLattice RetainedUnit SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A gauge field with values in `G` which agrees with `U₀` on `Q`**: `v⁻¹e^{iA}v`, with the data `A`, `v` of
`SmallWith`. -/
lemma smallWith_gField {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hS : SmallWith G S j Q U0 B α α₁) :
    ∃ Ug : Config N (SequenceAverages.N0 S), IsGField G Ug ∧
      ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → Ug μ x = U0 μ x := by
  obtain ⟨A, v, hv, hA, -, hgauge, -, -⟩ := hS
  refine ⟨fun μ x => (v x)⁻¹ * expU (Complex.I • A μ x) * v (x + unit _ μ), fun μ x => ?_, fun μ x hx hx' => ?_⟩
  · have hAexp : expU (Complex.I • A μ x) ∈ G.carrier := by
      have := (hA μ x).2 1
      rwa [Complex.ofReal_one, mul_one] at this
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv x)) hAexp) (hv _)
  · show (v x)⁻¹ * expU (Complex.I • A μ x) * v (x + unit _ μ) = U0 μ x
    rw [← hgauge μ x hx hx']
    show (v x)⁻¹ * (v x * U0 μ x * (v (x + unit _ μ))⁻¹) * v (x + unit _ μ) = U0 μ x
    group

/-- **The sites of the block of order `n` of `y` are within `Lⁿ` of `y`** in the distance `|·|_∞` of the lattice. -/
lemma dinf_of_mem_block (S : SeqDom) {n : ℕ} {y : Site (SequenceAverages.N0 S)} (hlat : Blocks.InLat S.L n y)
    {z : Site (SequenceAverages.N0 S)} (hz : z ∈ retainedAverageBlock (hS S) S.mT S.k n (c0Of S hlat)) :
    Blocks.dinf z y ≤ S.L ^ n := by
  unfold retainedAverageBlock at hz
  rw [baseOf_zero S hlat] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hLz : Lz (hS S) = (S.L : ℤ) := by rw [Lz, L_eq S]; push_cast; ring
  have hH := two_Hw (hS S) n 0
  rw [pow_zero, hLz] at hH
  refine Finset.sup_le fun σ _ => ?_
  have e : (ofs y w) σ - y σ = ((w σ : ℤ) : ZMod (SequenceAverages.N0 S)) := by simp [ofs]
  rw [e]
  refine (Blocks.cd_intCast_le _).trans ?_
  have h1 : -Hw (hS S) n 0 ≤ w σ := (hw σ).1
  have h2 : w σ ≤ Hw (hS S) n 0 := (hw σ).2
  have hp : (1 : ℤ) ≤ (S.L : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have h3 : |w σ| ≤ (S.L : ℤ) ^ n := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : ((w σ).natAbs : ℤ) ≤ ((S.L ^ n : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; push_cast; exact h3
  exact_mod_cast h4

variable [NeZero N]

/-- **The transports of a block near a small configuration at most double the norms** (`lem:block-average-transports`
on the block): at `𝐔 = e^{iB}U₀` on `Q` with `SmallWith` at the scale `j` and `α + α₁ ≤ c`, for a point `y` of `𝐁` of the
scale `n ≤ j + 1` whose sites within `Lⁿ` lie in `Q`, `‖Ad_{W_𝐔(y,x)}^{±1}Z‖ ≤ 2‖Z‖` for every `x` and `Z`. The number `c`
depends on `G` and `L = 2h + 1` only. -/
theorem Wf_double_small (G : GaugeGroup N) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
      SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, S.toDomSeq.sc y ≤ j + 1 →
      (∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ Q) →
      ∀ (x : Site (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨c₄, C₁, C₃, hc₄, -, -, hT⟩ := retained_block_average_transports G hGc hconn h hh
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  refine ⟨min (c₄ / (10 * Lr ^ 2)) (min (c₄ / Lr) (1 / 512)), lt_min (by positivity) (lt_min (by positivity)
    (by norm_num)), ?_⟩
  intro S hSh hn j Q U0 B α α₁ hα hα₁ hc hSW U hU y hy hsc hQ x Z
  subst hSh
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, ← L_eq S]
  have hc1 : α ≤ c₄ / (10 * Lr ^ 2) := by
    have := (min_le_left _ _ : min (c₄ / (10 * Lr ^ 2)) (min (c₄ / Lr) (1 / 512)) ≤ _); linarith
  have hc2 : α₁ ≤ c₄ / Lr := by
    have := (min_le_right _ _ : min (c₄ / (10 * Lr ^ 2)) (min (c₄ / Lr) (1 / 512)) ≤ _)
    have := min_le_left (c₄ / Lr) (1 / 512); linarith
  have hc3 : α ≤ 1 / 512 := by
    have := (min_le_right _ _ : min (c₄ / (10 * Lr ^ 2)) (min (c₄ / Lr) (1 / 512)) ≤ _)
    have := min_le_right (c₄ / Lr) (1 / 512); linarith
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  have he : Wf S U y x = Wlev S U (S.toDomSeq.sc y) y hlat x := dif_pos hlat
  rw [he]
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc y) with hn0 | hn0
  · -- a block of order `0`: the transport is `1`
    have key : ∀ (m : ℕ) (hl : Blocks.InLat S.L m y), m = 0 → Wlev S U m y hl x = 1 := by
      rintro m hl rfl; rfl
    rw [key _ hlat hn0, _root_.inv_one]
    simp only [Ad, Units.val_one, one_mul, mul_one, _root_.inv_one, and_self]
    linarith [norm_nonneg Z]
  · set n := S.toDomSeq.sc y with hndef
    obtain ⟨Ug, hUg, hUgQ⟩ := smallWith_gField hSW
    have hBlk : ∀ z ∈ retainedAverageBlock (hS S) S.mT S.k n (c0Of S hlat), z ∈ Q :=
      fun z hz => hQ z (dinf_of_mem_block S hlat hz)
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hLn : (S.L : ℝ) ^ n ≤ (S.L : ℝ) * (S.L : ℝ) ^ j := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) hsc
    have hLn0 : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos hL0 n
    have hLj0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos hL0 j
    -- the hypotheses of `lem:block-average-transports` on the block
    have hplaq : ∀ μ ν z, PlaqIn (retainedAverageBlock (hS S) S.mT S.k n (c0Of S hlat)) μ ν z →
        hs (((plaq Ug μ ν z : GLN) : Mat) - 1) ≤ 10 * α * Lr ^ 2 / (((2 * hS S + 1 : ℕ) : ℝ) ^ n) ^ 2 := by
      intro μ ν z ⟨h0, h1, h2, h3⟩
      have h0' := hBlk _ h0
      have h1' := hBlk _ h1
      have h2' := hBlk _ h2
      have h3' := hBlk _ h3
      have h3'' : z + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
      have hP : plaq Ug μ ν z = plaq U0 μ ν z := by
        apply plaq_congr
        intro ρ w hw
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hUgQ _ _ h0' h1'
        · exact hUgQ _ _ h1' h3'
        · exact hUgQ _ _ h2' h3''
        · exact hUgQ _ _ h0' h2'
      rw [hP]
      refine (smallWith_plaq G (NeZero.pos N) hSW hα hc3 μ ν z h0' h1' h2' h3').trans ?_
      rw [show (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) by rw [← L_eq S], hLS]
      have hinv : (((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ j) ^ 2 = 1 := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]
        exact inv_mul_cancel₀ (pow_pos hL0 _).ne'
      have hsq : ((S.L : ℝ) ^ n) ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hLn0.le hLn 2
      have hI0 : 0 ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ j := by positivity
      have key : (((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ n) ^ 2 ≤ (S.L : ℝ) ^ 2 := by
        calc (((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ n) ^ 2
            ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hI0
          _ = (S.L : ℝ) ^ 2 * ((((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ j) ^ 2) := by ring
          _ = (S.L : ℝ) ^ 2 := by rw [hinv, mul_one]
      rw [le_div_iff₀ (by positivity)]
      have h10 : 0 ≤ 10 * α := by positivity
      calc 10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ n) ^ 2
          = 10 * α * ((((S.L : ℝ) ^ 2)⁻¹) ^ j * ((S.L : ℝ) ^ n) ^ 2) := by ring
        _ ≤ 10 * α * (S.L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key h10
    have hA' : ∀ μ z, z ∈ retainedAverageBlock (hS S) S.mT S.k n (c0Of S hlat) →
        z + unit _ μ ∈ retainedAverageBlock (hS S) S.mT S.k n (c0Of S hlat) →
        B μ z ∈ G.lieC ∧ ‖B μ z‖ ≤ Lr * α₁ / (((2 * hS S + 1 : ℕ) : ℝ) ^ n) := by
      intro μ z hz hz'
      obtain ⟨A, v, -, -, hBl, -, hval, -⟩ := hSW
      refine ⟨hBl μ z, ?_⟩
      have hb := (hval μ z (hBlk z hz) (hBlk _ hz')).2
      rw [show (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) by rw [← L_eq S], hLS, le_div_iff₀ hLn0]
      have hBn := norm_nonneg (B μ z)
      calc ‖B μ z‖ * (S.L : ℝ) ^ n ≤ ‖B μ z‖ * ((S.L : ℝ) * (S.L : ℝ) ^ j) := mul_le_mul_of_nonneg_left hLn hBn
        _ = (S.L : ℝ) * ((S.L : ℝ) ^ j * ‖B μ z‖) := by ring
        _ ≤ (S.L : ℝ) * α₁ := mul_le_mul_of_nonneg_left hb hL0.le
    have hα₀ : 10 * α * Lr ^ 2 ≤ c₄ := by
      have h10 : 0 < 10 * Lr ^ 2 := by positivity
      rw [le_div_iff₀ h10] at hc1; linarith
    have hα₁' : Lr * α₁ ≤ c₄ := by
      rw [le_div_iff₀ (by linarith)] at hc2; linarith
    have hcl := hT S.mT S.k n hn0 hjk hn (c0Of S hlat) Ug hUg B (10 * α * Lr ^ 2) (Lr * α₁)
      (by positivity) hα₀ (by positivity) hα₁' hplaq hA'
    have hcong : ∀ p, retainedAverageTransport (hS S) S.mT S.k n (c0Of S hlat) U p =
        retainedAverageTransport (hS S) S.mT S.k n (c0Of S hlat) (AverageHolo.moveC Ug B) p := fun p =>
      retainedAverageTransport_congr_on_block (hS S) S.mT S.k n hjk (c0Of S hlat) hn U _
        (fun i z hz hz' => by
          rw [hU i z (hBlk z hz) (hBlk _ hz')]
          show expU (Complex.I • B i z) * U0 i z = expU (Complex.I • B i z) * Ug i z
          rw [hUgQ i z (hBlk z hz) (hBlk _ hz')]) p
    have hall : ∀ p, ‖Ad (retainedAverageTransport (hS S) S.mT S.k n (c0Of S hlat) U p) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (retainedAverageTransport (hS S) S.mT S.k n (c0Of S hlat) U p)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
      intro p
      rw [hcong p]
      obtain ⟨h1, h2, -⟩ := (hcl.2 p).2.2 Z
      exact ⟨h1, h2⟩
    exact hall _

/-- **The bounds of `SmallWith` at the scale `j` are bounds of `PlaqWith` at every scale `n ≤ j + 1`**, with the numbers
multiplied by `L²`, for a gauge field which agrees with `U₀` on `Q`. -/
lemma plaqWith_of_small (G : GaugeGroup N) {S : SeqDom} {j n : ℕ} (hnj : n ≤ j + 1)
    {Q : Set (Site (SequenceAverages.N0 S))} {U0 Ug : Config N (SequenceAverages.N0 S)}
    {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hS : SmallWith G S j Q U0 B α α₁) (hα : 0 ≤ α)
    (hα₁ : 0 ≤ α₁) (hα' : α ≤ 1 / 512) (hUg : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → Ug μ x = U0 μ x) :
    PlaqWith G S n Q Ug B ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) ^ 2 * α₁) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hLn : (S.L : ℝ) ^ n ≤ (S.L : ℝ) * (S.L : ℝ) ^ j := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL1 hnj
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
  obtain ⟨hpl, hlie, hval, hdiff⟩ := smallWith_plaqWith G (NeZero.pos N) hS hα hα'
  refine ⟨fun μ ν x h0 h1 h2 h3 => ?_, hlie, fun μ x h0 h1 => ?_, fun μ μ' ν x h0 h1 h2 h3 h4 => ?_⟩
  · -- the plaquettes: `10α(a₀/a_j)² ≤ 10L²α(a₀/a_n)²`
    have h3' : x + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
    have hPq : plaq Ug μ ν x = plaq U0 μ ν x := by
      apply plaq_congr
      intro ρ w hw
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hUg _ _ h0 h1
      · exact hUg _ _ h1 h3
      · exact hUg _ _ h2 h3'
      · exact hUg _ _ h0 h2
    rw [hPq]
    refine (hpl μ ν x h0 h1 h2 h3).trans ?_
    have hq0 : (0 : ℝ) ≤ ((S.L : ℝ) ^ 2)⁻¹ := by positivity
    have hq1 : ((S.L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    have hmono : (((S.L : ℝ) ^ 2)⁻¹) ^ (j + 1) ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ n := pow_le_pow_of_le_one hq0 hq1 hnj
    have hsplit : (((S.L : ℝ) ^ 2)⁻¹) ^ j = (S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ 2)⁻¹) ^ (j + 1) := by
      rw [pow_succ (((S.L : ℝ) ^ 2)⁻¹) j, mul_comm ((((S.L : ℝ) ^ 2)⁻¹) ^ j), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    calc 10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ j = 10 * α * ((S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ 2)⁻¹) ^ (j + 1)) := by
          rw [hsplit]
      _ ≤ 10 * α * ((S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ 2)⁻¹) ^ n) := by gcongr
      _ = 10 * ((S.L : ℝ) ^ 2 * α) * (((S.L : ℝ) ^ 2)⁻¹) ^ n := by ring
  · -- `a_n‖B‖ ≤ La_j‖B‖ ≤ Lα₁`
    have hb := hval μ x h0 h1
    calc (S.L : ℝ) ^ n * ‖B μ x‖ ≤ (S.L : ℝ) * (S.L : ℝ) ^ j * ‖B μ x‖ :=
          mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ = (S.L : ℝ) * ((S.L : ℝ) ^ j * ‖B μ x‖) := by ring
      _ ≤ (S.L : ℝ) * α₁ := mul_le_mul_of_nonneg_left hb hL0.le
      _ ≤ (S.L : ℝ) ^ 2 * α₁ := mul_le_mul_of_nonneg_right hLL hα₁
  · -- the covariant differences
    rw [hUg μ' x h0 h3]
    have hd := hdiff μ μ' ν x h0 h1 h2 h3 h4
    have ha := norm_nonneg (B μ x)
    have hb := norm_nonneg (Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x)
    have hsq : ((S.L : ℝ) ^ n) ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hLn 2
    calc (S.L : ℝ) ^ n * ‖B μ x‖ + ((S.L : ℝ) ^ n) ^ 2 * ‖Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x‖
        ≤ (S.L : ℝ) * (S.L : ℝ) ^ j * ‖B μ x‖ +
            (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x‖ := by
          gcongr
      _ ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * ‖B μ x‖ +
            ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x‖) := by
          have : (S.L : ℝ) * (S.L : ℝ) ^ j * ‖B μ x‖ ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * ‖B μ x‖) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLL hLj0) ha
          nlinarith
      _ ≤ (S.L : ℝ) ^ 2 * α₁ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- **The logarithm conditions of the cones at a configuration small on `Q`**: at `𝐔 = e^{iB}U₀` on `Q` with
`SmallWith` at the scale `j` and `α + α₁ ≤ c`, `QGood1` holds at the bonds of the level `n ≤ j + 1` whose two blocks lie
in `Q` (`ulf_qgood` at the gauge field `v⁻¹e^{iA}v` with the numbers `L²α`, `L²α₁`; `QGood1_local` on the cone, which
lies in the region of the bond, `coneB_of_region`, hence in the two blocks). The number `c` depends on `G` and `h`. -/
theorem qgood1_small (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → ∀ (n : ℕ), n ≤ S.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
      SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS S) S.mT S.k U n μ y := by
  obtain ⟨cq, hcq, hQG⟩ := ulf_qgood G hGc (NeZero.pos N) h hh
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  refine ⟨min (cq / (2 * Lr ^ 2)) (1 / 512), lt_min (by positivity) (by norm_num), ?_⟩
  intro S hSh hnn n hn j Q U0 B α α₁ hα hα₁ hc hnj hSW U hU μ y hy hy'
  subst hSh
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, ← L_eq S]
  have hc1 : α + α₁ ≤ cq / (2 * Lr ^ 2) := hc.trans (min_le_left _ _)
  have hc2 : α ≤ 1 / 512 := by
    have := min_le_right (cq / (2 * Lr ^ 2)) (1 / 512)
    linarith
  obtain ⟨Ug, hUg, hUgQ⟩ := smallWith_gField hSW
  have hPW := plaqWith_of_small G hnj hSW hα hα₁ hc2 hUgQ
  have hsm : (S.L : ℝ) ^ 2 * α + (S.L : ℝ) ^ 2 * α₁ < cq := by
    rw [← hLS, ← mul_add]
    have h2 : 0 < 2 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ h2] at hc1
    nlinarith
  have hq := hQG S rfl n hn Q Ug hUg B _ _ (by positivity) (by positivity) hsm hPW μ y hy hy'
  refine SFCov.QGood1_local hnn n μ y ?_ hq
  have hcone := coneB_of_region (hS S) S.mT S.k n hn hnn μ (cOf (hS S) S.mT S.k y)
    (fun i x => AverageHolo.moveC Ug B i x = U i x) (fun κ x' _ h1 h2 => by
      have hz := img_mem_of_blocks S hn hy hy' h1
      have hz' := img_mem_of_blocks S hn hy hy' h2
      rw [img_add_single] at hz'
      show expU (Complex.I • B κ _) * Ug κ _ = U κ _
      rw [hUgQ κ _ hz hz', hU κ _ hz hz']
      rfl)
  rwa [baseOf_top] at hcone

open BoxGeometry AxialReference in
/-- **The kernel bound of the averages at a configuration small on `Q`** (`lem:average-kernels`, the first bound,
`average_kernels_i_active`, at the levels of `e^{iB}v⁻¹e^{iA}v` which `ulf_order` describes; the averages read the
configuration on the cone of the bond only, `Qcomp_local`): at a bond `(μ, y)` of the level `n ≤ j + 1` whose two blocks
lie in `Q`, `‖(Q_n(𝐔)A)(μ, y)‖ ≤ 2L^{-4n}Σ_{b}‖A(b)‖`, the sum over the bonds of the region of the level `0`. -/
theorem Qcomp_small_le (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → ∀ (n : ℕ), n ≤ S.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
      SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q → ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U n A μ y‖ ≤
        2 * (((S.L : ℝ) ^ n) ^ 4)⁻¹ * ell1 (hS S) n μ 0
          (fun x ν => ‖A ν (img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x)‖) := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := ulf_order G hGc (NeZero.pos N) h hh
  obtain ⟨ck, CK, hck, hCK, hk⟩ := RelativeAverage.average_kernels_i_active (N := N) h hh
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  set K : ℝ := 4 * (2 * C₂ + 5) with hK
  have hK0 : 0 ≤ K := by positivity
  set M : ℝ := 8 * Lr ^ 3 * (CK + 1) * ((20 + K) * Lr ^ 2) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (min (δ / (20 * Lr ^ 2)) (1 / (512 * Lr ^ 2))) (min (ck / ((20 + K) * Lr ^ 2)) (1 / M)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSh hnn n hn j Q U0 B α α₁ hα hα₁ hc hnj hSW U hU μ y hy hy' A
  subst hSh
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, ← L_eq S]
  have hL2 : (1 : ℝ) ≤ Lr ^ 2 := one_le_pow₀ hL1
  have hL20 : (0 : ℝ) < Lr ^ 2 := by positivity
  -- the smallness
  have hc1 : 20 * (Lr ^ 2 * (α + α₁)) ≤ δ := by
    have := hc.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc2 : 512 * (Lr ^ 2 * (α + α₁)) ≤ 1 := by
    have := hc.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc3 : (20 + K) * (Lr ^ 2 * (α + α₁)) ≤ ck := by
    have := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc4 : M * (α + α₁) ≤ 1 := by
    have := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hM0] at this; linarith
  have hLα : α ≤ Lr ^ 2 * α := le_mul_of_one_le_left hα hL2
  have hLα₁ : 0 ≤ Lr ^ 2 * α₁ := by positivity
  have hLα0 : 0 ≤ Lr ^ 2 * α := by positivity
  have hα512 : α ≤ 1 / 512 := by nlinarith
  -- the levels of the continued configuration
  obtain ⟨Ug, hUg, hUgQ⟩ := smallWith_gField hSW
  have hPW := plaqWith_of_small G hnj hSW hα hα₁ hα512 hUgQ
  rw [← hLS] at hPW
  have hO := hOrd S rfl n hn Q Ug hUg B (Lr ^ 2 * α) (Lr ^ 2 * α₁) hLα0 hLα₁ (by nlinarith) (by nlinarith)
    (by nlinarith) hPW μ y hy hy'
  -- the average reads the configuration on the cone of the bond
  have hcone := coneB_of_region (hS S) S.mT S.k n hn hnn μ (cOf (hS S) S.mT S.k y)
    (fun i x => U i x = AverageHolo.moveC Ug B i x) (fun κ x' _ h1 h2 => by
      have hz := img_mem_of_blocks S hn hy hy' h1
      have hz' := img_mem_of_blocks S hn hy hy' h2
      rw [img_add_single] at hz'
      show U κ _ = expU (Complex.I • B κ _) * Ug κ _
      rw [hU κ _ hz hz', hUgQ κ _ hz hz']
      rfl)
  rw [baseOf_top] at hcone
  rw [SFLocality.Qcomp_local hnn U (AverageHolo.moveC Ug B) A n μ y hcone]
  -- the kernel bound along the levels
  set W := AverageHolo.moveC Ug B with hW
  set base := LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n with hbase
  set Lc : ℂ := ((2 * hS S + 1 : ℕ) : ℂ) with hLc
  set D : ∀ l, Fin 4 → Site (MultiscaleAverages.nn (hS S) S.mT S.k l) → Mat := fun l =>
    Lc ^ l • MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W l A with hD
  have hrec : ∀ l, l < n → ∀ ρ x, Lat (Lz (hS S)) (l + 1) x → Rg (hS S) n μ (l + 1) x →
      Rg (hS S) n μ (l + 1) (x + Lz (hS S) ^ (l + 1) • Pi.single ρ 1) →
      D (l + 1) ρ (img (hS S) (base (l + 1)) (l + 1) x) =
        Lc • Qlin (MultiscaleAverages.Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W l)
          (img (hS S) (base l) l x) ρ (hS S) (D l) := by
    intro l hl ρ x hx _ _
    have hup := LevelsBridge.up_img (hS S) S.mT S.k base l (by omega)
      (LevelsBridge.base_up (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n l hl (by omega)) x hx
    simp only [hD, Pi.smul_apply, LevelsBridge.qcomp_succ_apply, hup, map_smul, smul_smul, pow_succ]
    ring_nf
  have himg : ∀ l x' (w : Site (MultiscaleAverages.nn (hS S) S.mT S.k l)), Lat (Lz (hS S)) l x' →
      w = img (hS S) (base l) l (x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) w) :=
    fun l x' w hx' => by rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), Lat (Lz (hS S)) l x' → Lat (Lz (hS S)) l (x' + Lz (hS S) ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (MultiscaleAverages.nn (hS S) S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img (hS S) (base l) l x') (hS S) w ∨ Bp (img (hS S) (base l) l x') (hS S) κ w) →
      x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) w + Lz (hS S) ^ l • Pi.single ν 1 =
        x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hnn l) hw ν, smul_add, add_assoc]
  have hq : ∀ m : ℕ, ((Lr ^ 2)⁻¹) ^ m ≤ (Lr ^ m)⁻¹ := fun m => by
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  have H := hk n μ (MultiscaleAverages.nn (hS S) S.mT S.k) (fun l _ => hnn l) base
    (fun l => SFBounds.VBchain (hS S) S.mT S.k G Ug l)
    (fun l => MultiscaleAverages.Mpow (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W l)
    (fun l => RetainedAdmissiblePair.rawBaseLevelForm S G Ug B l) D
    (fun l => 2 * (10 * (Lr ^ 2 * α) * ((Lr ^ 2)⁻¹) ^ (n - l)))
    (fun l => K * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹)
    (20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁))
    (fun l => (SFBounds.VBchain_mem _ _ _ G hGc Ug hUg l).gauge)
    (fun l hl ν x hx h1 h2 => (hO.2.2.1 l hl.le ν x ⟨hx, h1, h2⟩).1)
    (fun l hl ρ x hx h1 h2 => ⟨fun μ' ν' z hz => hO.1.2.1 l hl ρ x ⟨hx, h1, h2⟩ μ' ν' z hz,
      fun ν z hb => by
        have hx'l : Lat (Lz (hS S)) l x := fun σ => (pow_dvd_pow (Lz (hS S)) (Nat.le_succ l)).trans (hx σ)
        rw [himg l x z hx'l]
        refine (hO.2.2.1 l hl.le ν _ ⟨hlatv l x _ hx'l, rg_box h1 h2 hb.1, ?_⟩).2.1
        rw [hsucc l x z ρ ν hb.1]
        exact rg_box h1 h2 hb.2⟩)
    (fun l _ => ⟨by positivity, by positivity, by
      have h1 := mul_le_mul_of_nonneg_left (hq (n - l)) (by positivity : (0 : ℝ) ≤ 20 * (Lr ^ 2 * α))
      have h2 : (0 : ℝ) ≤ (Lr ^ (n - l))⁻¹ := by positivity
      nlinarith⟩)
    (by positivity) (by nlinarith) (by
      have h1 : 20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁) ≤ (20 + K) * (Lr ^ 2 * (α + α₁)) := by nlinarith
      have h2 : 8 * Lr ^ 3 * CK * (20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁)) ≤
          8 * Lr ^ 3 * (CK + 1) * ((20 + K) * (Lr ^ 2 * (α + α₁))) := by
        have h3 : (0 : ℝ) ≤ 8 * Lr ^ 3 := by positivity
        have h4 : (0 : ℝ) ≤ 20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁) := by positivity
        calc 8 * Lr ^ 3 * CK * (20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁))
            ≤ 8 * Lr ^ 3 * (CK + 1) * (20 * (Lr ^ 2 * α) + K * (Lr ^ 2 * α₁)) := by
              gcongr; linarith
          _ ≤ 8 * Lr ^ 3 * (CK + 1) * ((20 + K) * (Lr ^ 2 * (α + α₁))) := by gcongr
      have h5 : 8 * Lr ^ 3 * (CK + 1) * ((20 + K) * (Lr ^ 2 * (α + α₁))) = M * (α + α₁) := by
        rw [hM]; ring
      linarith) hrec
  have hD0 : ∀ x ν, D 0 ν (img (hS S) (base 0) 0 x) = A ν (img (hS S) (base 0) 0 x) := fun x ν => by
    simp only [hD, pow_zero, one_smul, MultiscaleAverages.Qcomp_zero, LinearMap.id_apply]
  simp only [hD0] at H
  have hle := RelativeAverage.le_ell1 (f := fun x ν => ‖D n ν (img (hS S) (base n) n x)‖) (fun _ _ => norm_nonneg _)
    (rb_top (hS S) n μ)
  have hLcn : ‖Lc‖ = S.L := by rw [← hLS]; simp only [hLc, hLr, Complex.norm_natCast]
  have hbn : base n = y := by rw [hbase, baseOf_top]
  have hval : ‖D n μ (img (hS S) (base n) n 0)‖ = (S.L : ℝ) ^ n *
      ‖MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W n A μ y‖ := by
    rw [img_zero', hbn]
    simp only [hD, Pi.smul_apply, norm_smul, norm_pow, hLcn]
  have hq3 : ((Lr ^ 3)⁻¹) ^ n = (((S.L : ℝ) ^ n) ^ 3)⁻¹ := by
    rw [hLS, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm, inv_pow]
  rw [hq3] at H
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := by have := S.Lpos; positivity
  have key : (S.L : ℝ) ^ n *
      ‖MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) W n A μ y‖ ≤
      2 * (((S.L : ℝ) ^ n) ^ 3)⁻¹ * ell1 (hS S) n μ 0 (fun x ν => ‖A ν (img (hS S) (base 0) 0 x)‖) :=
    hval.symm.le.trans (hle.trans H)
  rw [← le_div_iff₀' hLn] at key
  refine key.trans (le_of_eq ?_)
  field_simp

/-- The fine site at the offset `x` from the block centre `y` of the level `j` is `y + x`. -/
lemma img_cOf_crd (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {y : Site (SequenceAverages.N0 S)}
    (hlat : Blocks.InLat S.L j y) (x : Fin 4 → ℤ) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k (crd S j (S.ef y))) j 0) 0 x =
      LatticePaths.ofs y x := by
  apply emb_injective S.Lpos (N0_eq S)
  show S.ef _ = S.ef _
  rw [ef_img_base S hj, RetainedGauge.levelPoint_crd S hj (S.ef_mem_TL_of hlat)]
  show _ = RetainedGauge.levelPoint S 0 (LatticePaths.ofs y x)
  rw [RetainedGauge.levelPoint_ofs S (Nat.zero_le _) y x]
  rfl

/-- **The kernel bound at a bond of the layers** (`Qcomp_small_le` in the form of `Qat`, the sum over the bonds `Bq` of the
box `X_c`): at `(j, y, μ) ∈ QB` whose ball of the radius `2a_j` about `y` lies in `Q`, at a configuration small on `Q`,
`‖Q(𝐔)A(c)‖ ≤ 2a_j^{-4}Σ_{b ∈ Bq}‖A(b)‖`. -/
theorem Qat_small_le (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 S)} {μ : Fin 4}, (j, y, μ) ∈ QB S →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → j ≤ j' + 1 →
      SmallWith G S j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖Qat S U A (j, y, μ)‖ ≤ 2 * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖A b.2 b.1‖ := by
  obtain ⟨c, hc, hQc⟩ := Qcomp_small_le G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh hnn j y μ hq j' Q U0 B α α₁ hα hα₁ hcα hjj hSW U hU hball A
  have hq' := hq
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hlp : RetainedGauge.levelPoint S j (crd S j (S.ef y)) = S.ef y :=
    RetainedGauge.levelPoint_crd S hjk (S.ef_mem_TL_of hlat)
  have hb1 : blockN S j (crd S j (S.ef y)) ⊆ Q := fun x hx => hball x (by
    have h1 : dist (S.ef x) (RetainedGauge.levelPoint S j (crd S j (S.ef y))) ≤ sp S.L S.k j / 2 := hx
    rw [hlp] at h1; linarith)
  have hb2 : blockN S j (crd S j (S.ef y) + unit _ μ) ⊆ Q := fun x hx => hball x (by
    have h1 : dist (S.ef x) (RetainedGauge.levelPoint S j (crd S j (S.ef y) + unit _ μ)) ≤ sp S.L S.k j / 2 := hx
    have hofs : crd S j (S.ef y) + unit _ μ = LatticePaths.ofs (crd S j (S.ef y)) (Pi.single μ 1) := by
      have := LatticePaths.ofs_add_single (crd S j (S.ef y)) 0 μ 1
      rw [zero_add, LatticePaths.ofs_zero, one_smul] at this
      exact this.symm
    rw [hofs, RetainedGauge.levelPoint_ofs S hjk, hlp] at h1
    have h2 : ‖(fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) * sp S.L S.k j :
        AddCircle (ellT S.L S.mT)))‖ ≤ sp S.L S.k j := by
      refine (pi_norm_le_iff_of_nonneg hsp.le).2 fun ν => ?_
      refine (Lattices.norm_coe_le _).trans ?_
      by_cases hν : ν = μ
      · subst hν; simp [abs_of_pos hsp]
      · simp [Pi.single_eq_of_ne hν, hsp.le]
    have h3 := dist_triangle (S.ef x) (S.ef y + fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
      sp S.L S.k j : AddCircle (ellT S.L S.mT))) (S.ef y)
    have h4 : dist (S.ef y + fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
        sp S.L S.k j : AddCircle (ellT S.L S.mT))) (S.ef y) ≤ sp S.L S.k j := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h2
    linarith)
  rw [Qat_eq S U A hlat, ← crd_ef S hjk hlat]
  refine (hQc S hSh hnn j hjk hα hα₁ hcα hjj hSW U hU μ _ hb1 hb2 A).trans ?_
  have himg : ∀ x : Fin 4 → ℤ, img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k
      (cOf (hS S) S.mT S.k (crd S j (S.ef y))) j 0) 0 x = y + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)) :=
    img_cOf_crd S hjk hlat
  simp only [himg]
  exact mul_le_mul_of_nonneg_left (ell1_le_Bq S hq (fun ν z => ‖A ν z‖) (fun _ _ => norm_nonneg _)) (by positivity)

end WalkLocalTransports
end CoreLean

end
