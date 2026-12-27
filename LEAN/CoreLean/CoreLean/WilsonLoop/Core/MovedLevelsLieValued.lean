module

public import CoreLean.P3B27b
public import CoreLean.RetainedUnitCircSum
public import CoreLean.WilsonLoop.Core.MovedLevelsOnBlocks
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The averages of a field moved by a form with values in `𝔤ᶜ`

The forms `A'_l` of the averages `M^l(e^{iX}U) = e^{iA'_l}U_l` of Core `prop:relative-average-order`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) have values in `𝔤ᶜ` if `X` has (`lem:real-points`).
This file reads this on the two blocks of the level `l` of a bond of `T^{(l+1)}`, for a form `X`
which is small with values in `𝔤ᶜ` in the blocks of the fine lattice below the bond only.

## Main definitions

* `CoreLean.Form1.cutOff`: the cut-off of a form to a set of bonds.

## Main statements

* `CoreLean.MultiscaleAverages.exists_Mpow_moveC_eq_lieC`: `M^l(e^{iX}U)(c) = e^{iB}M^l(U)(c)`
  with a small `B` in `𝔤ᶜ` at a bond `c` of `T^{(l)}`.
* `CoreLean.MultiscaleAverages.exists_Mpow_moveC_eq_on_boxBond_lieC`:
  `exists_Mpow_moveC_eq_on_boxBond` with a form `A'` with values in `𝔤ᶜ`.

## Implementation notes

Upstream's theorem on the values in `𝔤ᶜ` (`levels_moved_deviation_lieC`) assumes that all lattices
of the sequence have at least `4h + 4` sites per side.  The last one may have `2L = 4h + 2`.  The
averages up to the level `l` do not see the lattices above it, so we apply the theorem to the
sequence which ends at `T^{(l)}`, whose lattices have the same sizes (`Mpow_cast`).

## References

* Core `prop:relative-average-order`, `lem:real-points`, `def:average`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open LatticePaths BlockPaths RelativeAverage RegularAverages LatticeKappa StraightExtension
  BoxGeometry AxialStraightLattice AverageHolo LevelsBridge RetainedRegionalRegularAverages
open RetainedUnit (cOf)
open scoped Matrix.Norms.L2Operator

/-! ### The cut-off of a form -/

namespace Form1

variable {n : ℕ} {P : Fin 4 → Site n → Prop} {A : Form1 N n}

open Classical in
/-- **The cut-off of a form** to a set of bonds: `A` on the bonds of `P`, and `0` off them. -/
def cutOff (P : Fin 4 → Site n → Prop) (A : Form1 N n) : Form1 N n :=
  fun ν z ↦ if P ν z then A ν z else 0

theorem cutOff_of_pos {ν : Fin 4} {z : Site n} (h : P ν z) : cutOff P A ν z = A ν z :=
  ite_eq_left h

/-- The cut-off of a form has the property `p` of its values on `P` everywhere, if `0` has it. -/
theorem cutOff_mem {p : Matrix (Fin N) (Fin N) ℂ → Prop} (h0 : p 0)
    (hA : ∀ ν z, P ν z → p (A ν z)) (ν : Fin 4) (z : Site n) : p (cutOff P A ν z) := by
  unfold cutOff
  split_ifs with h
  exacts [hA ν z h, h0]

/-- The cut-off of a form is bounded by the bound of the form on `P`. -/
theorem norm_cutOff_le [NeZero n] {t : ℝ} (ht : 0 ≤ t) (hA : ∀ ν z, P ν z → ‖A ν z‖ ≤ t) :
    ‖cutOff P A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg ht).2 fun ν ↦ (pi_norm_le_iff_of_nonneg ht).2
    (cutOff_mem (p := (‖·‖ ≤ t)) (by simpa using ht) hA ν)

end Form1

namespace MultiscaleAverages

variable {h m k : ℕ}

/-! ### The region of a bond of a lower level -/

/-- The fine site below the site `x` of the level `l` of a region. -/
theorem ups_img {n : ℕ} (c : Fin 4 → ℤ) (hn : n ≤ k) :
    ∀ {l : ℕ}, l ≤ n → ∀ {x : Fin 4 → ℤ}, Lat (Lz h) l x →
      SFCov.ups h m k l (img h (baseOf h m k c n l) l x) = img h (baseOf h m k c n 0) 0 x
  | 0, _, _, _ => rfl
  | l + 1, hl, x, hx => by
    change SFCov.ups h m k l (up h m k l _) = _
    rw [up_img h m k _ l (by omega) (base_up h m k c n l hl (by omega)) x hx]
    exact ups_img c hn (by omega) (lat_le hx)

/-- The region of a bond `(x, ν)` of the level `l` of a region is `x` plus the region of the bond
at `0`. -/
theorem img_baseOf_cOf_img {n l : ℕ} (c : Fin 4 → ℤ) (hn : n ≤ k) (hl : l ≤ n) {x : Fin 4 → ℤ}
    (hx : Lat (Lz h) l x) (x' : Fin 4 → ℤ) :
    img h (baseOf h m k (cOf h m k (img h (baseOf h m k c n l) l x)) l 0) 0 x' =
      img h (baseOf h m k c n 0) 0 (x + x') := by
  rw [← RetainedUnit.ups_eq_baseOf h m k l (hl.trans hn), ups_img c hn hl hx,
    AxialRegular.img_img _ (fun _ ↦ by simp) fun _ ↦ by simp]

/-! ### The averages -/

/-- The case in which all lattices are large (`levels_moved_deviation_lieC`), for a form which is
small with values in `𝔤ᶜ` on the region of the bond only. -/
private theorem exists_Mpow_moveC_eq_lieC_of_forall [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (hh : 1 ≤ h) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε > 0, ∀ {m k l : ℕ}, l ≤ k → (∀ i, 4 * h + 4 ≤ nn h m k i) →
      ∀ (U : Config N (nn h m k 0)), IsGField G U → ∀ (X : Form1 N (nn h m k 0)) (ν : Fin 4)
        (z : Site (nn h m k l)),
      PlaqLeOnRegion h m k (cOf h m k z) l ν U (ε * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ l) →
      NormLeOnRegion h m k (cOf h m k z) l ν X (ε * (((2 * h + 1 : ℕ) : ℝ) ^ l)⁻¹) →
      (∀ ρ x, Rg h l ν 0 x → Rg h l ν 0 (x + Pi.single ρ 1) →
        X ρ (img h (baseOf h m k (cOf h m k z) l 0) 0 x) ∈ G.lieC) →
      ∃ B ∈ G.lieC, ‖B‖ ≤ ε₁ ∧ Mpow h m k (fun _ ↦ True) logM (moveC U X) l ν z =
        expU (Complex.I • B) * Mpow h m k (fun _ ↦ True) logM U l ν z := by
  classical
  obtain ⟨c, K, hc, hK, hdev⟩ := levels_moved_deviation_lieC G hG h hh
  refine ⟨min (c / 2) (ε₁ / (2 * (K + 1))), by positivity,
    fun {m k l} hl hn U hU X ν z hP hX hXl ↦ ?_⟩
  set ε : ℝ := min (c / 2) (ε₁ / (2 * (K + 1)))
  have hε : 0 < ε := by positivity
  have hεc : ε ≤ c / 2 := min_le_left _ _
  have hεK : ε ≤ ε₁ / (2 * (K + 1)) := min_le_right _ _
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  -- the form cut off at the region
  let P (ρ : Fin 4) (w : Site (nn h m k 0)) : Prop := ∃ x, Rg h l ν 0 x ∧
    Rg h l ν 0 (x + Pi.single ρ 1) ∧ img h (baseOf h m k (cOf h m k z) l 0) 0 x = w
  let Y := Form1.cutOff P X
  have hYX (ρ w) (hw : P ρ w) : Y ρ w = X ρ w := Form1.cutOff_of_pos hw
  have hYl : ∀ ρ w, Y ρ w ∈ G.lieC := Form1.cutOff_mem (p := (· ∈ G.lieC))
    ((GaugeGroup.mem_lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG)).1
      (Submodule.zero_mem _)) fun ρ w ⟨x, h0, h1, hx⟩ ↦ hx ▸ hXl ρ x h0 h1
  have hYn : ‖Y‖ < 2 * ε * (((2 * h + 1 : ℕ) : ℝ) ^ l)⁻¹ := by
    have h0 : 0 < ε * (((2 * h + 1 : ℕ) : ℝ) ^ l)⁻¹ := by positivity
    refine (Form1.norm_cutOff_le h0.le fun ρ w ⟨x, h0, h1, hx⟩ ↦ hx ▸ hX ρ x h0 h1).trans_lt ?_
    linarith
  obtain ⟨B, hBl, hB, hBn⟩ := hdev m k l ν hl hn (cOf h m k z) U Y ε (2 * ε) hU hε.le
    (by positivity) (by linarith) (by linarith) (fun ν' κ x _ ↦ hP ν' κ x) hYl hYn
  have hcone := coneB_region_all h m k l ν hl hn (cOf h m k z)
    (fun ρ w ↦ moveC U X ρ w = moveC U Y ρ w) (fun ρ x _ h0 h1 ↦ by
      simp only [moveC, hYX ρ _ ⟨x, h0, by simpa using h1, rfl⟩]) l le_rfl ν 0
    (fun _ ↦ dvd_zero _) (RetainedUnit.rg_top0 (h := h) l ν)
    (RetainedUnit.rg_top1 (h := h) l ν)
  rw [RetainedUnit.baseOf_top] at hB
  rw [RetainedUnit.img_zero', RetainedUnit.baseOf_top] at hcone
  refine ⟨B, hBl, hBn.trans ?_, (SFLocality.Mpow_local hn _ _ l ν z hcone).trans hB⟩
  calc K * (2 * ε) ≤ K * (2 * (ε₁ / (2 * (K + 1)))) := by gcongr
    _ = ε₁ * (K / (K + 1)) := by field_simp
    _ ≤ ε₁ * 1 := by
      gcongr
      exact (div_le_one (by positivity)).2 (by linarith)
    _ = ε₁ := mul_one _

/-- The region of a bond in the coordinates of a sequence with the same lattices. -/
theorem cast_img_baseOf_cOf {m' k' l : ℕ} (hmk : m + k = m' + k') (hl : l ≤ k) (hl' : l ≤ k')
    (z : Site (nn h m k l)) (x : Fin 4 → ℤ) :
    (img h (baseOf h m k (cOf h m k z) l 0) 0 x).cast
        (nn_eq_nn rfl hmk (Nat.zero_le _) (Nat.zero_le _)) =
      img h (baseOf h m' k' (cOf h m' k' (z.cast (nn_eq_nn rfl hmk hl hl'))) l 0) 0 x := by
  have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (c : Fin 4 → ℤ),
      (img h (fun σ ↦ ((c σ : ℤ) : ZMod n)) 0 x).cast e =
        img h (fun σ ↦ ((c σ : ℤ) : ZMod n')) 0 x := by
    intro n n' _ _ e c
    subst e
    rfl
  have hc : cOf h m' k' (z.cast (nn_eq_nn rfl hmk hl hl')) = cOf h m k z :=
    funext fun σ ↦ congrArg Nat.cast (Site.val_cast_apply _ z σ)
  rw [hc]
  exact key _ _

/-- **The average of a field moved by a form with values in `𝔤ᶜ`** (Core,
`prop:relative-average-order`, `lem:real-points`): for `ε₁ > 0` there is `ε > 0`, depending on the
group, `h` and `ε₁` only, such that for a bond `c` of `T^{(l)}`, a gauge field `U` with plaquettes
at most `ε L^{-2l}`, and a form `X` with values in `𝔤ᶜ` of norm at most `ε L^{-l}`, both in the
blocks of `c`, `M^l(e^{iX}U)(c) = e^{iB}M^l(U)(c)` with `B ∈ 𝔤ᶜ`, `‖B‖ ≤ ε₁`. -/
theorem exists_Mpow_moveC_eq_lieC [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε > 0, ∀ {m k l : ℕ}, l ≤ k → 4 * h + 4 ≤ nn h m k l →
      ∀ (U : Config N (nn h m k 0)), IsGField G U → ∀ (X : Form1 N (nn h m k 0)) (ν : Fin 4)
        (z : Site (nn h m k l)),
      PlaqLeOnRegion h m k (cOf h m k z) l ν U (ε * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ l) →
      NormLeOnRegion h m k (cOf h m k z) l ν X (ε * (((2 * h + 1 : ℕ) : ℝ) ^ l)⁻¹) →
      (∀ ρ x, Rg h l ν 0 x → Rg h l ν 0 (x + Pi.single ρ 1) →
        X ρ (img h (baseOf h m k (cOf h m k z) l 0) 0 x) ∈ G.lieC) →
      ∃ B ∈ G.lieC, ‖B‖ ≤ ε₁ ∧ Mpow h m k (fun _ ↦ True) logM (moveC U X) l ν z =
        expU (Complex.I • B) * Mpow h m k (fun _ ↦ True) logM U l ν z := by
  obtain ⟨ε, hε, H⟩ := exists_Mpow_moveC_eq_lieC_of_forall G hG hh hε₁
  refine ⟨ε, hε, fun {m k l} hl hn U hU X ν z hP hX hXl ↦ ?_⟩
  obtain ⟨m', hmk⟩ : ∃ m', m + k = m' + l := ⟨m + k - l, by omega⟩
  have e₀ := nn_eq_nn (h := h) rfl hmk (Nat.zero_le _) (Nat.zero_le _)
  have e := nn_eq_nn (h := h) rfl hmk hl le_rfl
  have hn' (i : ℕ) : 4 * h + 4 ≤ nn h m' l i := by
    refine (hn.trans_eq e).trans ?_
    rw [nn, nn, Nat.sub_self]
    gcongr
    omega
  have hi := cast_img_baseOf_cOf (h := h) hmk hl le_rfl z
  have hU' : IsGField G (U.cast e₀) := fun ρ w ↦ by
    obtain ⟨y, rfl⟩ := Site.cast_surjective e₀ w
    rw [Config.cast_apply_cast]
    exact hU ρ y
  obtain ⟨B, hBl, hBn, hB⟩ := H le_rfl hn' (U.cast e₀) hU' (Form1.cast e₀ X) ν (z.cast e)
    (fun ν' κ x h0 h1 h2 h3 ↦ by
      rw [← hi, plaq_cast]
      exact hP ν' κ x h0 h1 h2 h3)
    (fun ρ x h0 h1 ↦ by
      rw [← hi, Form1.cast_apply_cast]
      exact hX ρ x h0 h1)
    fun ρ x h0 h1 ↦ by
      rw [← hi, Form1.cast_apply_cast]
      exact hXl ρ x h0 h1
  refine ⟨B, hBl, hBn, ?_⟩
  rw [← AverageHolo.moveC_cast, Mpow_cast rfl hmk _ _ _ hl le_rfl,
    Mpow_cast rfl hmk _ _ _ hl le_rfl, Config.cast_apply_cast, Config.cast_apply_cast] at hB
  exact hB

/-- **The averages of a field moved by a form with values in `𝔤ᶜ`, on the two blocks of a bond**
(Core, `prop:relative-average-order`, `lem:real-points`): in the setting of
`exists_Mpow_moveC_eq_on_boxBond`, if `X` has values in `𝔤ᶜ` in the blocks of the bond, then `A'`
can be chosen with values in `𝔤ᶜ`. -/
theorem exists_Mpow_moveC_eq_on_boxBond_lieC [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (hh : 1 ≤ h) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε > 0, ∀ {m k l : ℕ}, l < k → (∀ i ≤ l, 4 * h + 4 ≤ nn h m k i) →
      ∀ (U : Config N (nn h m k 0)), IsGField G U → ∀ (X : Form1 N (nn h m k 0)) (κ : Fin 4)
        (y : Site (nn h m k (l + 1))),
      PlaqLeOnRegion h m k (cOf h m k y) (l + 1) κ U
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (l + 1)) →
      NormLeOnRegion h m k (cOf h m k y) (l + 1) κ X
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹) →
      (∀ ρ x, Rg h (l + 1) κ 0 x → Rg h (l + 1) κ 0 (x + Pi.single ρ 1) →
        X ρ (img h (baseOf h m k (cOf h m k y) (l + 1) 0) 0 x) ∈ G.lieC) →
      (∀ μ' ν' z, PlaqIn (boxR (up h m k l y) (loD h) (hiD h κ κ)) μ' ν' z →
        hs ((plaq (chartLevels G h m k U l) μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε₁) ∧
      ∃ A' : Form1 N (nn h m k l), (∀ ν z, A' ν z ∈ G.lieC) ∧
        ∀ ν z, BoxBond (up h m k l y) h κ ν z →
          Mpow h m k (fun _ ↦ True) logM (moveC U X) l ν z =
            moveC (chartLevels G h m k U l) A' ν z ∧ ‖A' ν z‖ ≤ ε₁ := by
  classical
  obtain ⟨ε, hε, H⟩ := exists_Mpow_moveC_eq_on_boxBond G hG hh hε₁
  obtain ⟨ε', hε', H'⟩ := exists_Mpow_moveC_eq_lieC G hG hh hε₁
  have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  refine ⟨min ε ε', by positivity, fun {m k l} hl hn U hU X κ y hP hX hXl ↦ ?_⟩
  obtain ⟨hchart, hpl, -⟩ := H hl hn U hU X κ y
    (hP.mono (by gcongr; exact min_le_left _ _)) (hX.mono (by gcongr; exact min_le_left _ _))
  refine ⟨hpl, ?_⟩
  have key (ν : Fin 4) (z : Site (nn h m k l)) (hz : BoxBond (up h m k l y) h κ ν z) :
      ∃ B ∈ G.lieC, ‖B‖ ≤ ε₁ ∧ Mpow h m k (fun _ ↦ True) logM (moveC U X) l ν z =
        expU (Complex.I • B) * Mpow h m k (fun _ ↦ True) logM U l ν z := by
    have hy : up h m k l y = img h (baseOf h m k (cOf h m k y) (l + 1) l) l 0 := by
      rw [RetainedUnit.img_zero', ← base_up h m k _ (l + 1) l (by omega) hl,
        RetainedUnit.baseOf_top]
    rw [hy] at hz
    obtain ⟨x, hx, r0, r1, rfl⟩ := box_site (hn l le_rfl) _ (fun _ ↦ dvd_zero _)
      (RetainedUnit.rg_top0 (h := h) (l + 1) κ) (RetainedUnit.rg_top1 (h := h) (l + 1) κ) hz
    -- the region of the bond `(z, ν)` is a part of the region of the bond `(y, κ)`
    have hR {x' : Fin 4 → ℤ} (hx' : Rg h l ν 0 x') : Rg h (l + 1) κ 0 (x + x') :=
      rg_sub (Nat.zero_le _) l.le_succ r0 r1 r1 hx'
    have hi := img_baseOf_cOf_img (m := m) (cOf h m k y) hl l.le_succ hx
    refine H' hl.le (hn l le_rfl) U hU X ν _ (fun ν' ρ x' h0 h1 h2 h3 ↦ ?_)
      (fun ρ x' h0 h1 ↦ ?_) fun ρ x' h0 h1 ↦ ?_
    · rw [hi]
      refine (hP ν' ρ (x + x') (hR h0) (by simpa only [add_assoc] using hR h1)
        (by simpa only [add_assoc] using hR h2)
        (by simpa only [add_assoc] using hR h3)).trans ?_
      gcongr ?_ * ?_
      · exact min_le_right _ _
      · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
          l.le_succ
    · rw [hi]
      refine (hX ρ (x + x') (hR h0) (by simpa only [add_assoc] using hR h1)).trans ?_
      gcongr
      · exact min_le_right _ _
      · exact l.le_succ
    · rw [hi]
      exact hXl ρ (x + x') (hR h0) (by simpa only [add_assoc] using hR h1)
  choose! B hBl hBn hB using key
  refine ⟨Form1.cutOff (BoxBond (up h m k l y) h κ) B, Form1.cutOff_mem (p := (· ∈ G.lieC))
    ((GaugeGroup.mem_lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG)).1
      (Submodule.zero_mem _)) hBl, fun ν z hz ↦ ?_⟩
  rw [moveC, Form1.cutOff_of_pos hz, hB ν z hz, hchart ν z hz]
  exact ⟨rfl, hBn ν z hz⟩

end MultiscaleAverages

end CoreLean
