module

public import CoreLean.WilsonLoop.Core.SourceSplitGauge
import CoreLean.DW2a
import CoreLean.LocalUnitsCommInputs
import CoreLean.LocalUnitsEnvelopes
import CoreLean.LocalUnitsSource
import CoreLean.ParamLocR
import CoreLean.ShortestExists
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.Core.PairSpaceGauge

/-!
# The splitting of a source in divergence form at an intermediate scale

A source `(K, ψ, 0)` of run B in divergence form is only Hölder continuous, and its divergence is
not bounded by its block norm.  Near a cube it is split at the scale `ρ ≈ θ^s a_n`, `θ = a₀/a_n`:
the part below `ρ` is small in the block norms of a smaller exponent, and the part above `ρ` is
smooth.

## Main definitions

* `IsBlockHolder`: the bounds of one component of a source near a point of `𝐁`.
* `gaugeMean`: the double mean of a `0`-form in a gauge.
* `IsSmoothPart`: the bounds of the part above the scale.

## Main statements

* `isBlockHolder_sub_gaugeMean`, `norm_Dfw_gaugeMean_le`, `norm_Dfw_gaugeMean_osc_le`: Supplement
  `eq:split-bounds` for one component.
* `exists_split_of_isNearOne`: the splitting near one cube, with an absolute constant.
* `exists_split_source`: the splitting, uniform in the two runs.

## Implementation notes

* The means are taken in the gauge of the cube, `K₁ = Ad_u⁻¹ M_ρ M_ρ Ad_u K`.  The estimates are
  made for `Ad_u K` at the configuration `U^u`, which is near the identity.
* The splitting depends on the cube, through its gauge.

## References

Supplement `lem:two-run-one-cube`(ii), `eq:split-scale`, `eq:split-means`, `eq:split-bounds`; Core
`def:walk-cubes`(iv), `def:divergence-kinds`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies Transports LatticePaths

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### One component of a source in divergence form -/

section Component

variable [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The bounds of one component of a source near a point `y` of `𝐁`** (Core
`def:divergence-kinds`(iv), `eq:local-holder-norm`): the values on `Δ̃(y)` and the Hölder quotient
formed with the transports of `U` are at most `A`. -/
structure IsBlockHolder (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) (A : ℝ)
    (f : Form0 N (SequenceAverages.N0 S)) : Prop where
  /-- The values on `Δ̃(y)`. -/
  value : ∀ x ∈ blockTilde y, ‖f x‖ ≤ A
  /-- The Hölder bound on `Δ̃(y)`. -/
  holder : ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, ∀ γ, x ≠ x' → IsShortest x x' γ →
    ‖Ad (U.hol γ) (f x') - f x‖ ≤ (Blocks.d1 x x' / aB S y) ^ β * A

/-- The components of a source whose block norm at `y` is at most `M`. -/
theorem isBlockHolder_of_divKind {U : Config N (SequenceAverages.N0 S)} {β : ℝ} {y : Bp S} {M : ℝ}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} (h : (divKind β).blk U (K, ψ, p) y ≤ M) :
    (∀ μ ν, IsBlockHolder U β y (a0 S * aB S y * M) (K μ ν)) ∧
      IsBlockHolder U β y (a0 S * aB S y * M) ψ := by
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := divKind_parts β U (K, ψ, p) y h
  exact ⟨fun μ ν ↦ ⟨h₁ μ ν, fun x hx x' hx' γ ↦ h₃ μ ν x x' γ hx hx'⟩,
    ⟨h₂, fun x hx x' hx' γ ↦ h₄ x x' γ hx hx'⟩⟩

omit [NeZero N] in
/-- The block norm at `y` of a source without `1`-form from the bounds of its components. -/
theorem divKind_blk_le {U : Config N (SequenceAverages.N0 S)} {β : ℝ} {y : Bp S} {A : ℝ}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} (hA : 0 ≤ A)
    (hK : ∀ μ ν, IsBlockHolder U β y A (K μ ν)) (hψ : IsBlockHolder U β y A ψ) :
    (divKind β).blk U (K, ψ, 0) y ≤ (a0 S * aB S y)⁻¹ * (4 * A) := by
  have hholder {ι : Type} (F : ι → Form0 N (SequenceAverages.N0 S))
      (hF : ∀ i, IsBlockHolder U β y A (F i)) : localHolder U β F y ≤ A := by
    refine Real.sSup_le ?_ hA
    rintro _ ⟨i, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hpos : 0 < (Blocks.d1 x x' : ℝ) / aB S y :=
      div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
    rw [Real.rpow_neg hpos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
    exact (hF i).holder x hx x' hx' γ hne hγ
  have h₀ : supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) ≤ 0 :=
    supSet_le_of _ _ le_rfl fun x _ ↦ by
      rw [show (fun i ↦ (0 : Form1 N (SequenceAverages.N0 S)) i x) = 0 from rfl, norm_zero]
  have h₁ : supSet (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (blockTilde y) ≤ A :=
    supSet_le_of _ _ hA fun x hx ↦
      (pi_norm_le_iff_of_nonneg hA).2 fun i ↦ (hK i.1 i.2).value x hx
  have h₂ : supSet (fun _ : Unit ↦ ψ) (blockTilde y) ≤ A :=
    supSet_le_of _ _ hA fun x hx ↦ (pi_norm_le_iff_of_nonneg hA).2 fun _ ↦ hψ.value x hx
  have h₃ := hholder (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) fun i ↦ hK i.1 i.2
  have h₄ := hholder (fun _ : Unit ↦ ψ) fun _ ↦ hψ
  have ha : 0 ≤ (a0 S * aB S y)⁻¹ := inv_nonneg.2 (mul_pos (a0_pos S) (aB_pos S y)).le
  calc (divKind β).blk U (K, ψ, 0) y
      = supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) +
        (a0 S * aB S y)⁻¹ * (supSet (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) y +
          supSet (fun _ : Unit ↦ ψ) (blockTilde y) + localHolder U β (fun _ : Unit ↦ ψ) y) := rfl
    _ ≤ 0 + (a0 S * aB S y)⁻¹ * (4 * A) :=
        add_le_add h₀ (mul_le_mul_of_nonneg_left (by linarith) ha)
    _ = _ := zero_add _

variable {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The Hölder differences along a path are invariant under a unitary gauge transformation. -/
theorem norm_Ad_hol_gauge_sub_eq (hu : ∀ x, IsU (u x)) {x x' : Fine}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (f : Form0 N (SequenceAverages.N0 S)) :
    ‖Ad ((U.gauge u).hol γ) (AdF0 u f x') - AdF0 u f x‖ = ‖Ad (U.hol γ) (f x') - f x‖ := by
  rw [AdF0, AdF0, Ad_hol_gauge_sub hγ.isPathFromTo, SupportCont.opNorm_Ad_unitary (hu x)]

/-- **A component of a source in the gauge of the cube** (Supplement `lem:two-run-one-cube`(ii), the
bounds of the parts): where all sites have the scale `j`, the bounds at the points of `𝐁` in `Q`
give the values and the Hölder bound at all distances on a set `P` whose neighbourhood lies in
`Q`. -/
theorem isHolderOn_AdF0 {j : ℕ} (hsc : ∀ x, S.toDomSeq.sc x = j) {P Q : Set Fine}
    (hu : ∀ x, IsU (u x)) (hV : IsNearOne (U.gauge u) Q ((S.L : ℝ) ^ j)⁻¹)
    (hPQ : ∀ x ∈ P, ∀ z, Blocks.dinf z x ≤ 2 * S.L ^ j → z ∈ Q) {b A : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ 1) {f : Form0 N (SequenceAverages.N0 S)}
    (hf : ∀ y : Bp S, y.1 ∈ Q → IsBlockHolder U b y A f) :
    IsHolderOn (AdF0 u f) P ((S.L : ℝ) ^ j) A b := by
  have hΛ : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hnorm (x : Fine) : ‖AdF0 u f x‖ = ‖f x‖ := SupportCont.opNorm_Ad_unitary (hu x) _
  have hbc (x : Fine) : 2 * Blocks.dinf x (bcB S x).1 < S.L ^ j := by
    have h₁ := dinf_bc_le x
    have h₂ := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc x)
    rw [hsc] at h₁ h₂
    change 2 * Blocks.dinf x (SmallFieldBlocks.bc S.toDomSeq x) < _
    omega
  have hy (x) (hx : x ∈ P) : (bcB S x).1 ∈ Q := hPQ x hx _ (by
    rw [Blocks.dinf_comm]; have := hbc x; omega)
  have hmem (x z : Fine) (h : Blocks.dinf x (bcB S z).1 < S.L ^ j) : x ∈ blockTilde (bcB S z) := by
    change Blocks.dinf x _ < S.L ^ S.toDomSeq.sc _
    rwa [hsc]
  have hval (x) (hx : x ∈ P) : ‖AdF0 u f x‖ ≤ A := by
    rw [hnorm]
    exact (hf _ (hy x hx)).value x (hmem x x (by have := hbc x; omega))
  refine ⟨hval, fun z hz z' hz' ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hval z hz)
  set t : ℝ := Blocks.dinf z z' / (S.L : ℝ) ^ j with ht
  have ht0 : 0 ≤ t := by positivity
  rcases eq_or_ne z' z with rfl | hne
  · rw [sub_self, norm_zero]; positivity
  rcases le_or_gt (2 * Blocks.dinf z z') (S.L ^ j) with hnear | hfar
  · -- both sites lie in the enlarged block of the block point of `z'`
    have hd1 : Blocks.d1 z' z ≤ 4 * Blocks.dinf z z' := by
      rw [Blocks.dinf_comm z z']; exact d1_le_four_dinf' z' z
    have hd1t : (Blocks.d1 z' z : ℝ) / (S.L : ℝ) ^ j ≤ 4 * t := by
      rw [ht, ← mul_div_assoc]
      gcongr
      exact_mod_cast hd1
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hΛ]
      exact_mod_cast (show Blocks.dinf z z' ≤ S.L ^ j by omega)
    obtain ⟨γ, hγ⟩ := exists_shortest z' z
    have h₁ := (hf _ (hy z' hz')).holder z' (hmem z' z' (by have := hbc z'; omega)) z
      (hmem z z' (by
        have := hbc z'
        have := Blocks.dinf_triangle z z' (bcB S z').1
        omega)) γ hne hγ
    rw [← norm_Ad_hol_gauge_sub_eq hu hγ, aB, hsc] at h₁
    have h₂ := hV.norm_Ad_hol_sub_le hγ
      (fun w hw ↦ hPQ z' hz' w (by omega)) (AdF0 u f z)
    have h₃ : ((Blocks.d1 z' z : ℝ) / (S.L : ℝ) ^ j) ^ b ≤ 4 * t ^ b := by
      refine (Real.rpow_le_rpow (by positivity) hd1t hb).trans ?_
      rw [Real.mul_rpow (by norm_num) ht0]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb').trans_eq (Real.rpow_one 4)
    have h₄ : t ≤ t ^ b := by
      rcases ht0.eq_or_lt with h | h
      · rw [← h]; positivity
      · exact (Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge h ht1 hb')
    have h₅ : 2 * ((Blocks.d1 z' z : ℝ) * ((S.L : ℝ) ^ j)⁻¹) * ‖AdF0 u f z‖ ≤ 8 * t ^ b * A := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul (by linarith) (hval z hz) (norm_nonneg _) (by positivity)
    have h₆ := mul_le_mul_of_nonneg_right h₃ hA
    rw [← sub_sub_sub_cancel_left _ _ (Ad ((U.gauge u).hol γ) (AdF0 u f z)), norm_sub_rev]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · have ht2 : 1 / 2 ≤ t := by
      have : (S.L : ℝ) ^ j < 2 * Blocks.dinf z z' := by exact_mod_cast hfar
      rw [ht, le_div_iff₀ hΛ]
      linarith
    have h₁ : 1 / 2 ≤ t ^ b := calc
      (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2) ^ b := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb'
      _ ≤ t ^ b := Real.rpow_le_rpow (by norm_num) ht2 hb
    have h₂ := mul_le_mul_of_nonneg_left h₁ hA
    refine (norm_sub_le _ _).trans ?_
    linarith [hval z hz, hval z' hz']

/-- **The mean of a `0`-form in the gauge `u`** (Supplement `eq:split-means`): the
form `Ad_u⁻¹ M_ρ M_ρ Ad_u f`, the double mean without transports of the form in the gauge. -/
def gaugeMean (u : Fine → GLN) (k : ℕ) (f : Form0 N (SequenceAverages.N0 S)) :
    Form0 N (SequenceAverages.N0 S) :=
  fun x ↦ Ad (u x)⁻¹ (doubleMean k (AdF0 u f) x)

omit [NeZero N] in
/-- In the gauge `u` the mean is the double mean. -/
theorem AdF0_gaugeMean (u : Fine → GLN) (k : ℕ) (f : Form0 N (SequenceAverages.N0 S)) :
    AdF0 u (gaugeMean u k f) = doubleMean k (AdF0 u f) := by
  funext x
  rw [AdF0, gaugeMean, ← Ad_mul, mul_inv_cancel, Ad_one]

omit [NeZero N] in
/-- The mean commutes with the change of the sign, so the means of a `2`-form are a `2`-form. -/
theorem gaugeMean_neg (u : Fine → GLN) (k : ℕ) (f : Form0 N (SequenceAverages.N0 S)) (x : Fine) :
    gaugeMean u k (fun z ↦ -f z) x = -gaugeMean u k f x := by
  rw [gaugeMean, gaugeMean, ← Ad_neg, ← doubleMean_neg]
  exact congrArg (fun X ↦ Ad (u x)⁻¹ (doubleMean k X x)) (funext fun z ↦ Ad_neg _ _)

variable {P Q : Set (Site (SequenceAverages.N0 S))} {j k : ℕ}
  {f : Form0 N (SequenceAverages.N0 S)} {A β θ : ℝ}

/-- **The part below the scale** (Supplement `eq:split-bounds` and the part below the scale `ρ`):
its values and its Hölder quotient of the exponent `β` are at most `864 θ^η A`. -/
theorem isBlockHolder_sub_gaugeMean (hβ : 0 < β) (hβ' : β < 1) (hk : IsSplitRadius β θ (S.L ^ j) k)
    (hθ : 0 < θ) (hsc : ∀ x, S.toDomSeq.sc x = j) (hu : ∀ x, IsU (u x))
    (hV : IsNearOne (U.gauge u) Q ((S.L : ℝ) ^ j)⁻¹)
    (hX : IsHolderOn (AdF0 u f) P (S.L ^ j) A (upperExp β)) {y : Bp S}
    (hP : ∀ x ∈ blockTilde y, ∀ z, Blocks.dinf z x ≤ 2 * k → z ∈ P)
    (hQ : ∀ x ∈ blockTilde y, ∀ z, Blocks.dinf z x ≤ 8 * S.L ^ j → z ∈ Q) :
    IsBlockHolder U β y (864 * (A * θ ^ oneCubeExp β)) (f - gaugeMean u k f) := by
  have hΛ : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hsub (x : Fine) : AdF0 u (f - gaugeMean u k f) x =
      AdF0 u f x - doubleMean k (AdF0 u f) x := by
    rw [← AdF0_gaugeMean u k f]
    exact Ad_sub _ _ _
  have hval (x) (hx : x ∈ blockTilde y) : ‖AdF0 u (f - gaugeMean u k f) x‖ ≤
      48 * (A * θ ^ oneCubeExp β) := by
    rw [hsub]
    exact hX.norm_sub_mean_le hβ hβ' hΛ hk (hP x hx)
  have hT (x) (hx : x ∈ blockTilde y) : 0 ≤ A * θ ^ oneCubeExp β := by
    linarith [(norm_nonneg _).trans (hval x hx)]
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' γ hne hγ ↦ ?_⟩
  · have h : ‖AdF0 u (f - gaugeMean u k f) x‖ = ‖(f - gaugeMean u k f) x‖ :=
      SupportCont.opNorm_Ad_unitary (hu x) _
    rw [← h]
    linarith [hval x hx, hT x hx]
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (hT x hx) (Real.rpow_pos_of_pos hθ _)
  rw [← norm_Ad_hol_gauge_sub_eq hu hγ, aB, hsc]
  set t : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with ht
  have ht0 : 0 ≤ t := by positivity
  have hd8 : Blocks.d1 x x' ≤ 8 * S.L ^ j := by
    have h₁ := d1_le_four_dinf' x x'
    have h₂ := Blocks.dinf_triangle x y.1 x'
    have h₃ : Blocks.dinf x y.1 < S.L ^ j := by rw [← hsc y.1]; exact hx
    have h₄ : Blocks.dinf x' y.1 < S.L ^ j := by rw [← hsc y.1]; exact hx'
    rw [Blocks.dinf_comm y.1 x'] at h₂
    omega
  have ht8 : t ≤ 8 := (div_le_iff₀ hΛ).2 (by exact_mod_cast hd8)
  have htβ : t ≤ 8 * t ^ β := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; positivity
    · calc t = t ^ (1 - β) * t ^ β := by rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]
        _ ≤ 8 * t ^ β := by
          gcongr
          refine (Real.rpow_le_rpow ht0 ht8 (by linarith)).trans ?_
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
            (Real.rpow_one 8)
  -- the difference in the gauge of the cube
  have h₁ : ‖AdF0 u (f - gaugeMean u k f) x' - AdF0 u (f - gaugeMean u k f) x‖ ≤
      96 * (A * θ ^ oneCubeExp β) * t ^ β := by
    rw [hsub, hsub, norm_sub_rev]
    refine (norm_sub_doubleMean_sub_le_of_holder (b := upperExp β) (β := β) (H := 12 * A) hΛ
      (by positivity) hβ.le (by unfold upperExp; linarith) (by unfold upperExp; linarith)
      hX.holder hP hx hx').trans ?_
    calc 4 * (12 * A) * ((Blocks.dinf x x' : ℝ) / (S.L : ℝ) ^ j) ^ β *
          ((k : ℝ) / (S.L : ℝ) ^ j) ^ (upperExp β - β)
        ≤ 4 * (12 * A) * t ^ β * (2 * θ ^ oneCubeExp β) := by
          gcongr
          · rw [ht]
            gcongr
            exact_mod_cast Blocks.dinf_le_d1 x x'
          · exact hk.holder
      _ = _ := by ring
  -- the transport
  have h₂ := hV.norm_Ad_hol_sub_le hγ (fun w hw ↦ hQ x hx w (hw.trans hd8))
    (AdF0 u (f - gaugeMean u k f) x')
  rw [← div_eq_mul_inv, ← ht] at h₂
  have h₃ : 2 * t * ‖AdF0 u (f - gaugeMean u k f) x'‖ ≤
      2 * (8 * t ^ β) * (48 * (A * θ ^ oneCubeExp β)) :=
    mul_le_mul (by linarith) (hval x' hx') (norm_nonneg _) (by positivity)
  rw [← sub_add_sub_cancel _ (AdF0 u (f - gaugeMean u k f) x')]
  refine (norm_add_le _ _).trans ?_
  linarith

omit [NeZero N] in
/-- **The values above the scale** (Supplement `eq:split-bounds`). -/
theorem norm_gaugeMean_le (hu : ∀ x, IsU (u x)) {b Λ : ℝ} (hX : IsHolderOn (AdF0 u f) P Λ A b)
    {x : Fine} (hP : ∀ z, Blocks.dinf z x ≤ 2 * k → z ∈ P) : ‖gaugeMean u k f x‖ ≤ A := by
  rw [gaugeMean, SupportCont.opNorm_Ad_unitary (IsU.inv (hu x))]
  exact norm_doubleMean_le fun z hz ↦ hX.value z (hP z hz)

omit [NeZero N] in
/-- The covariant differences of the mean, in the gauge. -/
theorem AdF0_Dfw_gaugeMean (a : ℂ) (κ : Fin 4) (x : Fine) :
    AdF0 u (Dfw a U κ (gaugeMean u k f)) x =
      a⁻¹ • (Ad (U.gauge u κ x) (doubleMean k (AdF0 u f) (x + unit _ κ)) -
        doubleMean k (AdF0 u f) x) := by
  rw [← Dfw_gauge, AdF0_gaugeMean, Dfw]

omit [NeZero N] in
/-- **The covariant first differences above the scale** (Supplement `eq:split-bounds`). -/
theorem norm_Dfw_gaugeMean_le (hβ : 0 < β) (hβ' : β < 1) (hk : IsSplitRadius β θ (S.L ^ j) k)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hu : ∀ x, IsU (u x))
    (hV : IsNearOne (U.gauge u) P ((S.L : ℝ) ^ j)⁻¹)
    (hX : IsHolderOn (AdF0 u f) P (S.L ^ j) A (upperExp β)) (a : ℂ) (κ : Fin 4) {x : Fine}
    (hP : ∀ z, Blocks.dinf z x ≤ 2 * k + 1 → z ∈ P) :
    ‖Dfw a U κ (gaugeMean u k f) x‖ ≤
      ‖a‖⁻¹ * (38 * (A * (((S.L : ℝ) ^ j)⁻¹ * θ ^ (-oneCubeExp β)))) := by
  have hΛ : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have h : ‖AdF0 u (Dfw a U κ (gaugeMean u k f)) x‖ = ‖Dfw a U κ (gaugeMean u k f) x‖ :=
    SupportCont.opNorm_Ad_unitary (hu x) _
  rw [← h, AdF0_Dfw_gaugeMean, norm_smul, norm_inv]
  gcongr
  exact hX.norm_Ad_doubleMean_sub_le hβ hβ' hΛ hθ hθ' hk hV κ hP

omit [NeZero N] in
/-- **The change of the covariant first differences over one bond above the scale** (Supplement
`eq:split-bounds`, and the bound of `∂w` in the step on the mismatch). -/
theorem norm_Dfw_gaugeMean_osc_le (hβ : 0 < β) (hβ' : β < 1)
    (hk : IsSplitRadius β θ (S.L ^ j) k) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hθΛ : 1 ≤ θ * (S.L : ℝ) ^ j)
    (hu : ∀ x, IsU (u x)) (hV : IsNearOne (U.gauge u) P ((S.L : ℝ) ^ j)⁻¹)
    (hX : IsHolderOn (AdF0 u f) P (S.L ^ j) A (upperExp β)) (a : ℂ) (κ l : Fin 4) {x : Fine}
    (hP : ∀ z, Blocks.dinf z x ≤ 2 * k + 2 → z ∈ P) :
    ‖Ad (U l x) (Dfw a U κ (gaugeMean u k f) (x + unit _ l)) - Dfw a U κ (gaugeMean u k f) x‖ ≤
      ‖a‖⁻¹ * (200 * (A * (((S.L : ℝ) ^ j)⁻¹ * θ ^ (2 / 3 : ℝ)))) := by
  have h : ‖Ad (U.gauge u l x) (AdF0 u (Dfw a U κ (gaugeMean u k f)) (x + unit _ l)) -
      AdF0 u (Dfw a U κ (gaugeMean u k f)) x‖ =
      ‖Ad (U l x) (Dfw a U κ (gaugeMean u k f) (x + unit _ l)) -
        Dfw a U κ (gaugeMean u k f) x‖ := by
    simp only [Config.gauge, AdF0, Ad_gauge]
    rw [← Ad_sub, SupportCont.opNorm_Ad_unitary (hu x)]
  rw [← h, AdF0_Dfw_gaugeMean, AdF0_Dfw_gaugeMean, Ad_smul, ← smul_sub, norm_smul, norm_inv]
  gcongr
  exact hX.norm_Ad_Ad_doubleMean_sub_le hβ hβ' hθ hθ' hθΛ hk hV κ l hP

end Component

/-! ### The splitting -/

/-- **The smooth part of a source** near a set `X` of sites of run B (Supplement `eq:split-bounds`):
bounds of the values, of the first covariant differences, and of their changes over one bond. -/
structure IsSmoothPart {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (X : Set (Site (SequenceAverages.N0 S))) {ι : Type} (f : ι → Form0 N (SequenceAverages.N0 S))
    (M₀ M₁ ω : ℝ) : Prop where
  /-- The values. -/
  value : ∀ i, ∀ x ∈ X, ‖f i x‖ ≤ M₀
  /-- The first covariant differences. -/
  diff : ∀ i κ, ∀ x ∈ X, ‖Dfw (PairConcrete.aC S) U κ (f i) x‖ ≤ M₁
  /-- The changes of the first covariant differences over one bond. -/
  osc : ∀ i κ l, ∀ x ∈ X, ‖Ad (U l x) (Dfw (PairConcrete.aC S) U κ (f i) (x + unit _ l)) -
    Dfw (PairConcrete.aC S) U κ (f i) x‖ ≤ ω

/-- The bounds of a smooth part hold near a smaller set. -/
theorem IsSmoothPart.mono {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {X Y : Set (Site (SequenceAverages.N0 S))} {ι : Type}
    {f : ι → Form0 N (SequenceAverages.N0 S)} {M₀ M₁ ω : ℝ} (h : IsSmoothPart U Y f M₀ M₁ ω)
    (hXY : X ⊆ Y) : IsSmoothPart U X f M₀ M₁ ω :=
  ⟨fun i x hx ↦ h.value i x (hXY hx), fun i κ x hx ↦ h.diff i κ x (hXY hx),
    fun i κ l x hx ↦ h.osc i κ l x (hXY hx)⟩

/-- **The means of the components of a source are smooth** (Supplement `eq:split-bounds`), with the
values of the components at most `a₋₁ Λ M`, `Λ = L^j`. -/
theorem isSmoothPart_gaugeMean [NeZero N] {S : SeqDom} {P X : Set (Site (SequenceAverages.N0 S))}
    {j k : ℕ} {β θ M : ℝ} {ι : Type} {F : ι → Form0 N (SequenceAverages.N0 S)}
    {U : Config N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hβ : 0 < β) (hβ' : β < 1)
    (hk : IsSplitRadius β θ (S.L ^ j) k) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hθΛ : 1 ≤ θ * (S.L : ℝ) ^ j) (hu : ∀ x, IsU (u x))
    (hV : IsNearOne (U.gauge u) P ((S.L : ℝ) ^ j)⁻¹)
    (hF : ∀ i, IsHolderOn (AdF0 u (F i)) P (S.L ^ j) (a0 S * (S.L : ℝ) ^ j * M) (upperExp β))
    (hM : ∀ x ∈ X, 0 ≤ M) (hP : ∀ x ∈ X, ∀ z, Blocks.dinf z x ≤ 2 * k + 2 → z ∈ P) :
    IsSmoothPart U X (fun i ↦ gaugeMean u k (F i)) (3456 * (a0 S * (S.L : ℝ) ^ j) * M)
      (3456 * θ ^ (-oneCubeExp β) * M) (3456 * θ ^ (2 / 3 : ℝ) * M) := by
  have hΛ : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have ha0 := a0_pos S
  have hna : ‖PairConcrete.aC S‖ = a0 S := by
    rw [PairConcrete.aC, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hcancel (c t : ℝ) : (a0 S)⁻¹ * (c * (a0 S * (S.L : ℝ) ^ j * M * (((S.L : ℝ) ^ j)⁻¹ * t))) =
      c * t * M := by
    field_simp
  refine ⟨fun i x hx ↦ ?_, fun i κ x hx ↦ ?_, fun i κ l x hx ↦ ?_⟩ <;> have hM' := hM x hx
  · refine (norm_gaugeMean_le hu (hF i) fun z hz ↦ hP x hx z (by omega)).trans ?_
    have : 0 ≤ a0 S * (S.L : ℝ) ^ j * M := by positivity
    linarith
  · refine (norm_Dfw_gaugeMean_le hβ hβ' hk hθ hθ' hu hV (hF i) _ κ
      fun z hz ↦ hP x hx z (by omega)).trans ?_
    rw [hna, hcancel]
    gcongr
    norm_num
  · refine (norm_Dfw_gaugeMean_osc_le hβ hβ' hk hθ hθ' hθΛ hu hV (hF i) _ κ l (hP x hx)).trans ?_
    rw [hna, hcancel]
    gcongr
    norm_num

/-- A site within `12 a_j` of a site of `□̃^r` lies in `□̃^{r+1}`, `j` the scale of the cube. -/
theorem mem_enl_succ_of_dinf_le {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {q : Cube S hM hR} {r : ℕ} {x z : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q r)
    (hz : Blocks.dinf z x ≤ 12 * S.L ^ (q.1 : ℕ)) : z ∈ enl q (r + 1) := by
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx
  change dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  have h₁ : dist (S.ef z) (S.ef x) ≤ sM S q.1 := by
    rw [dist_ef_eq, sM, sp_eq_a0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
    exact_mod_cast hz.trans (Nat.mul_le_mul_right _ hM)
  have h₂ := dist_triangle (S.ef z) (S.ef x) (cubeC hM hR (q := q))
  push_cast
  linarith

/-- **The splitting near one cube of the scale `j`** on a sequence whose sites all have this scale
(Supplement `eq:split-scale`, `eq:split-means`, `eq:split-bounds`), for a configuration near the
identity on `□̃⁹` in a gauge `u`.  The constant does not depend on anything. -/
theorem exists_split_of_isNearOne [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {q : Cube S hM hR} {j : ℕ} (hq : (q.1 : ℕ) = j)
    (hsc : ∀ x, S.toDomSeq.sc x = j) {β θ : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hθΛ : 1 ≤ θ * (S.L : ℝ) ^ j) {U : Config N (SequenceAverages.N0 S)}
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, IsU (u x))
    (hV : IsNearOne (U.gauge u) (enl q 9) ((S.L : ℝ) ^ j)⁻¹)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {M : ℝ}
    (hK : ∀ μ μ' x, K μ μ' x = -K μ' μ x)
    (hKψ : ∀ y : Bp S, y.1 ∈ enl q 4 → (divKind (upperExp β)).blk U (K, ψ, 0) y ≤ M) :
    ∃ (K₁ : Form2 N (SequenceAverages.N0 S)) (ψ₁ : Form0 N (SequenceAverages.N0 S)),
      (∀ μ μ' x, K₁ μ μ' x = -K₁ μ' μ x) ∧
      (∀ y : Bp S, y.1 ∈ enl q 1 →
        (divKind β).blk U (K - K₁, ψ - ψ₁, 0) y ≤ 3456 * θ ^ oneCubeExp β * M) ∧
      IsSmoothPart U (enl q 2) (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K₁ i.1 i.2) fun _ : Unit ↦ ψ₁)
        (3456 * (a0 S * (S.L : ℝ) ^ j) * M) (3456 * θ ^ (-oneCubeExp β) * M)
        (3456 * θ ^ (2 / 3 : ℝ) * M) := by
  have hΛ0 : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hLj : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.Lpos
  have hb : 0 ≤ upperExp β := by unfold upperExp; linarith
  have hb1 : upperExp β ≤ 1 := by unfold upperExp; linarith
  have ha0 := a0_pos S
  obtain ⟨k, hk⟩ := exists_isSplitRadius hβ hβ' hθ hθ' hθΛ
  have hkL : k ≤ 2 * S.L ^ j := by
    have h : (k : ℝ) ≤ ((2 * S.L ^ j : ℕ) : ℝ) := by push_cast; exact hk.le
    exact Nat.cast_le.1 h
  -- the neighbourhoods in the cube
  have hstep {r : ℕ} {x z : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q r)
      (hz : Blocks.dinf z x ≤ 12 * S.L ^ j) : z ∈ enl q (r + 1) :=
    mem_enl_succ_of_dinf_le hx (by rwa [hq])
  have hV4 := hV.mono (enl_mono q (show 4 ≤ 9 by norm_num))
  have hV3 := hV.mono (enl_mono q (show 3 ≤ 9 by norm_num))
  have haB (y : Bp S) : a0 S * aB S y = a0 S * (S.L : ℝ) ^ j := by rw [aB, hsc]
  have hM0 {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 3) : 0 ≤ M := by
    refine ((divKind_isBlockNorm _).nonneg _ _ _).trans (hKψ (bcB S x) (hstep hx ?_))
    rw [Blocks.dinf_comm]
    have h := dinf_bc_lt x
    rw [hsc] at h
    exact h.le.trans (by omega)
  -- the components in the gauge of the cube
  have hcomp (f : Form0 N (SequenceAverages.N0 S)) (hf : ∀ y : Bp S, y.1 ∈ enl q 4 →
        IsBlockHolder U (upperExp β) y (a0 S * aB S y * M) f) :
      IsHolderOn (AdF0 u f) (enl q 3) ((S.L : ℝ) ^ j) (a0 S * (S.L : ℝ) ^ j * M) (upperExp β) :=
    isHolderOn_AdF0 hsc hu hV4 (fun x hx z hz ↦ hstep hx (by omega)) hb hb1
      fun y hy ↦ haB y ▸ hf y hy
  have hXK (μ ν : Fin 4) := hcomp (K μ ν) fun y hy ↦ (isBlockHolder_of_divKind (hKψ y hy)).1 μ ν
  have hXψ := hcomp ψ fun y hy ↦ (isBlockHolder_of_divKind (hKψ y hy)).2
  refine ⟨fun μ ν ↦ gaugeMean u k (K μ ν), gaugeMean u k ψ, fun μ ν x ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · rw [← gaugeMean_neg]
    exact congrArg (gaugeMean u k · x) (funext fun z ↦ hK μ ν z)
  · -- the part below the scale
    have htilde (x) (hx : x ∈ blockTilde y) : x ∈ enl q 2 := hstep hy (by
      have h : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
      rw [hsc] at h
      omega)
    have hbelow (f) (hX : IsHolderOn (AdF0 u f) (enl q 3) ((S.L : ℝ) ^ j)
        (a0 S * (S.L : ℝ) ^ j * M) (upperExp β)) :=
      isBlockHolder_sub_gaugeMean hβ hβ' hk hθ hsc hu hV3 hX (y := y)
        (fun x hx z hz ↦ hstep (htilde x hx) (by omega))
        (fun x hx z hz ↦ hstep (htilde x hx) (by omega))
    have hM' : 0 ≤ M := hM0 (enl_mono q (show 1 ≤ 3 by norm_num) hy)
    refine (divKind_blk_le (by positivity) (fun μ ν ↦ hbelow _ (hXK μ ν))
      (hbelow _ hXψ)).trans_eq ?_
    rw [haB]
    field_simp
    ring
  · -- the part above the scale
    have hball {r : ℕ} (hr : r ≤ 2 * k + 2) {x : Site (SequenceAverages.N0 S)}
        (hx : x ∈ enl q 2) (z) (hz : Blocks.dinf z x ≤ r) : z ∈ enl q 3 := hstep hx (by omega)
    have hF (i : Fin 4 × Fin 4 ⊕ Unit) := hcomp
      (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (fun _ : Unit ↦ ψ) i) fun y hy ↦ by
        have h := isBlockHolder_of_divKind (hKψ y hy)
        rcases i with i | i
        exacts [h.1 i.1 i.2, h.2]
    have e : (Sum.elim (fun i : Fin 4 × Fin 4 ↦ gaugeMean u k (K i.1 i.2)) fun _ : Unit ↦
        gaugeMean u k ψ) = fun i ↦ gaugeMean u k
          (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (fun _ : Unit ↦ ψ) i) := by
      funext i
      rcases i with i | i <;> rfl
    rw [e]
    exact isSmoothPart_gaugeMean hβ hβ' hk hθ hθ' hθΛ hu hV3 hF
      (fun x hx ↦ hM0 (enl_mono q (show 2 ≤ 3 by norm_num) hx))
      (fun x hx ↦ hball le_rfl hx)

/-- **The splitting of a source in divergence form** (Supplement `eq:split-scale`, `eq:split-means`,
`eq:split-bounds`): near a cube the part below the scale `ρ` is small in the block norms with the
exponent `β`, and the remaining part is smooth.  The source is read on the fourth enlargement of the
cube, whose ninth enlargement lies in `Y`.  The changes of the first differences have the exponent
`2/3`, which is at most the exponent `1 - s - γ_u` of the Supplement. -/
theorem exists_split_source [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (L : ℕ) (β : ℝ)
    (hβ : 0 < β) (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C _ _ ↦
      ∀ q : DCube W.hD', enl q.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ (K : Form2 N (SequenceAverages.N0 W.sh.fine)) (ψ : Form0 N (SequenceAverages.N0 W.sh.fine))
        (M : ℝ), (∀ μ μ' x, K μ μ' x = -K μ' μ x) →
      (∀ y : Bp W.sh.fine, y.1 ∈ enl q.1 4 →
        (divKind (upperExp β)).blk W.Φ.U (K, ψ, 0) y ≤ M) →
      ∃ (K₁ : Form2 N (SequenceAverages.N0 W.sh.fine))
        (ψ₁ : Form0 N (SequenceAverages.N0 W.sh.fine)),
        (∀ μ μ' x, K₁ μ μ' x = -K₁ μ' μ x) ∧
        (∀ y : Bp W.sh.fine, y.1 ∈ enl q.1 1 →
          (divKind β).blk W.Φ.U (K - K₁, ψ - ψ₁, 0) y ≤ C * W.gain ^ oneCubeExp β * M) ∧
        IsSmoothPart W.Φ.U (enl q.1 2)
          (Sum.elim (fun i : Fin 4 × Fin 4 ↦ K₁ i.1 i.2) fun _ : Unit ↦ ψ₁)
          (C * sp W.A.L W.A.k W.n * M) (C * W.gain ^ (-oneCubeExp β) * M)
          (C * W.gain ^ (2 / 3 : ℝ) * M) := by
  refine ⟨0, 0, 0, 1 / 320, 1, by norm_num, one_pos, fun mM _ ↦ ⟨3456, by norm_num, 1, one_pos, ?_⟩⟩
  intro cc cE γ _ hcc _ _ _ _ W hW q hqY K ψ M hK hM
  have hq : (q.1.1 : ℕ) = W.n + 1 := W.torus.scale_fine_eq q.2
  have hsp : sp W.A.L W.A.k W.n = a0 W.sh.fine * (W.sh.fine.L : ℝ) ^ (W.n + 1) := by
    rw [mul_comm, ← sp_eq_a0]
    exact (W.A.sp_shift W.n).symm
  have hθΛ : 1 ≤ W.gain * (W.sh.fine.L : ℝ) ^ (W.n + 1) := by
    have hL : (1 : ℝ) ≤ W.A.L := by exact_mod_cast W.A.Lpos
    change 1 ≤ W.gain * (W.A.L : ℝ) ^ (W.n + 1)
    rw [W.gain_eq, pow_succ, inv_mul_cancel_left₀ (by positivity)]
    exact hL
  -- the gauge of the cube
  obtain ⟨α, α₁, hα, hα₁, hαc, hsmall⟩ : W.Φ ∈ QSmall G cc 9 q.1 := by
    have h := (hW.admB β (Or.inl rfl) q.1 0 q.2 (Nat.zero_le _) hqY).1
    rw [QY, ite_eq_left rfl] at h
    exact h.1
  obtain ⟨u, huG, hV⟩ := exists_gauge_isNearOne hG hα hα₁ (by linarith) hW.gauge
    (WalkFamilies.smallOn_of_smallCfg hsmall)
  rw [hq] at hV
  rw [hsp]
  exact exists_split_of_isNearOne hq W.torus.isFull_fine.sc_eq hβ hβ' W.gain_pos W.gain_le_one hθΛ
    (fun x ↦ G.unitary _ (huG x)) hV hK hM

end CoreLean.WilsonLoop
