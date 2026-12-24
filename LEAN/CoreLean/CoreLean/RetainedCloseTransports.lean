module

public import CoreLean.CloseTransports
public import CoreLean.AxialFamilies
public import CoreLean.BlockHolonomiesII

@[expose] public section

/-! The canonical mean transports of close real configurations on one block. -/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedCloseTransports

open LatticePaths LatticeKappa BlockPaths RelativeAverage MeanTransports RegularAverages

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A block at a site of the finer lattice. -/
def block {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) : Set (Site n) :=
  boxR y (AxialReference.loB h) fun _ => (h : ℤ)

/-- The canonical transport satisfies the mean equation for the manuscript's path
family, with the increasing path as its reference. -/
def MeanDefined {n : ℕ} [NeZero n] (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) : Prop :=
  IsMeanOf (fun i : Fin (nG h x) => holG V y h x (enumG h x i))
    ((enumG h x).symm (suppOrd h x)) (trans V y h x)

/-- The lemma on close transports with its single radius and the manuscript's constants.
Both configurations are read only on bonds with two ends in the block. -/
def CloseTransportsAt (G : GaugeGroup N) (ρG : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (V₀ V : Config N n) (y : Site n) (h : ℕ) (α : ℝ),
    let L : ℝ := (2 * h + 1 : ℕ)
    1 ≤ h →
    (∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h →
      V₀.val b ∈ G.carrier ∧ V.val b ∈ G.carrier) →
    BlockHolonomies.PlaqBoundHS V₀ (block y h) (ρG / (200 * Real.sqrt N * L ^ 2)) →
    (∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α) →
    α ≤ ρG / (24 * Real.pi * L) →
    ∀ x : Pts h, MeanDefined V₀ y h x ∧ MeanDefined V y h x ∧
      ∃ Z ∈ G.lie, trans V y h x * (trans V₀ y h x)⁻¹ = expU (Complex.I • Z) ∧
        ‖Z‖ ≤ 48 * Real.pi * L * α

private theorem stair_ends_in_block {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : Pts h)
    (l : List (Fin 4)) (hl : l.Perm [0, 1, 2, 3]) (b : Bond n)
    (hb : b ∈ stair y (offP h x) l 0) : b.site ∈ block y h ∧ b.plus ∈ block y h := by
  obtain ⟨v, v', hv, hv', hs, hp⟩ :=
    stair_ends y y 0 (offP h x) (ofs_zero y).symm (offP_inM h x) l
      (hl.nodup_iff.2 (by decide)) b hb
  rw [zero_add] at hs hp
  exact ⟨⟨v, hv, hs⟩, ⟨v', hv', hp⟩⟩

private theorem canonical_mean_of_pair_bound {n : ℕ} [NeZero n] (V : Config N n)
    (y : Site n) (h : ℕ) (x : Pts h)
    (hPair : ∀ l l' : List (Fin 4), l.Perm [0, 1, 2, 3] → l'.Perm [0, 1, 2, 3] →
      ‖((V.hol (stair y (offP h x) l 0) * (V.hol (stair y (offP h x) l' 0))⁻¹ : GLN) : Mat)
        - 1‖ ≤ 1 / 2048) :
    MeanDefined V y h x := by
  let W := fun i : Fin (nG h x) => holG V y h x (enumG h x i)
  let i₀ : Fin (nG h x) := ⟨0, card_ords_pos _⟩
  let i₁ := (enumG h x).symm (suppOrd h x)
  let Y := expsG V y h x
  have hd : ∀ i, ‖((W i * (W i₀)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2048 := fun i =>
    hPair (ordG h x (enumG h x i)) (ordG h x (enumG h x i₀))
      (ordG_perm h x _) (ordG_perm h x _)
  have hY : ∀ i, ‖Y i‖ ≤ 1 / 1024 := by
    intro i
    change ‖(1 / Complex.I : ℂ) • LogM ((W i * (W i₀)⁻¹ : GLN) : Mat)‖ ≤ _
    rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    exact (norm_LogM_le ((hd i).trans (by norm_num))).trans (by linarith [hd i])
  have hY' : ∀ i, ‖Y i‖ ≤ 1 / 512 := fun i => (hY i).trans (by norm_num)
  have hexp : ∀ i, W i = expU (Complex.I • Y i) * W i₀ := by
    intro i
    have he : expU (Complex.I • Y i) = W i * (W i₀)⁻¹ := by
      apply Units.ext
      change exp (Complex.I • ((1 / Complex.I : ℂ) • LogM ((W i * (W i₀)⁻¹ : GLN) : Mat))) = _
      rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM]
      linarith [hd i]
    rw [he, inv_mul_cancel_right]
  have hV : ‖meanV Y‖ ≤ 1 / 512 := by
    have hm := norm_meanV_le (card_ords_pos _) hY' (1 / 1024) hY
    linarith
  have hProd : ‖meanV Y‖ * ‖Y i₁‖ ≤ (1 / 512 : ℝ) * (1 / 1024) :=
    mul_le_mul hV (hY i₁) (norm_nonneg _) (by norm_num)
  change IsMeanOf W i₁ (mean Y (W i₀))
  refine ⟨psi (meanV Y) (-Y i₁), ?_, ?_, ?_⟩
  · have hh := norm_psi_le' (A := meanV Y) (B := -Y i₁)
      (hV.trans (by norm_num)) (by rw [norm_neg]; exact (hY i₁).trans (by norm_num))
    rw [norm_neg] at hh
    linarith [hY i₁]
  · have hSmall : ‖meanV Y‖ + ‖-Y i₁‖ < Real.log 2 := by
      rw [norm_neg]
      linarith [Real.log_two_gt_d9, hY i₁]
    rw [← expU_mul_expU hSmall, expU_I_neg, hexp i₁, mean]
    group
  · simpa only [← hexp] using mean_spec (card_ords_pos _) hY' (W i₀)

/-- Extend a configuration on the bonds of a set by the identity on the other bonds. -/
noncomputable def extend {n : ℕ} [NeZero n] (B : Set (Site n)) (V : Config N n) :
    Config N n := by
  classical
  exact fun μ x => if x ∈ B ∧ x + unit n μ ∈ B then V μ x else 1

theorem extend_isGField {n : ℕ} [NeZero n] {G : GaugeGroup N} {B : Set (Site n)}
    {V : Config N n}
    (hV : ∀ b : Bond n, b.site ∈ B → b.plus ∈ B → V.val b ∈ G.carrier) :
    IsGField G (extend B V) := by
  intro μ x
  unfold extend
  split_ifs with hx
  · exact hV ⟨x, μ, true⟩ hx.1 hx.2
  · exact G.carrier.one_mem

theorem extend_val {n : ℕ} [NeZero n] {B : Set (Site n)} (V : Config N n) (b : Bond n)
    (hb : b.site ∈ B) (hb' : b.plus ∈ B) : (extend B V).val b = V.val b := by
  rcases b with ⟨x, μ, b⟩
  cases b
  · have hx : x - unit n μ ∈ B := hb'
    simp [Config.val, extend, hx, show x ∈ B from hb]
  · have hx : x + unit n μ ∈ B := hb'
    simp [Config.val, extend, show x ∈ B from hb, hx]

private theorem extend_stair {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (x : Pts h) (l : List (Fin 4)) (hl : l.Perm [0, 1, 2, 3])
    {B : Set (Site n)} (hB : block y h ⊆ B) :
    (extend B V).hol (stair y (offP h x) l 0) = V.hol (stair y (offP h x) l 0) := by
  unfold Config.hol
  congr 1
  apply List.map_congr_left
  intro b hb
  exact extend_val V b (hB (stair_ends_in_block y h x l hl b hb).1)
    (hB (stair_ends_in_block y h x l hl b hb).2)

theorem extend_trans_of_subset {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (x : Pts h) {B : Set (Site n)} (hB : block y h ⊆ B) :
    trans (extend B V) y h x = trans V y h x := by
  have hG (Γ : Ords (offP h x)) : holG (extend B V) y h x Γ = holG V y h x Γ :=
    extend_stair V y h x (ordG h x Γ) (ordG_perm h x Γ) hB
  have hE : expsG (extend B V) y h x = expsG V y h x := by
    funext i
    simp only [expsG, hG]
  exact congrArg₂ mean hE (hG (firstG h x))

/-- A path of the block is read unchanged in the extended field. -/
theorem extend_holG_of_subset {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (x : Pts h) (Γ : Ords (offP h x)) {B : Set (Site n)} (hB : block y h ⊆ B) :
    holG (extend B V) y h x Γ = holG V y h x Γ :=
  extend_stair V y h x (ordG h x Γ) (ordG_perm h x Γ) hB

private theorem extend_trans {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (x : Pts h) :
    trans (extend (block y h) V) y h x = trans V y h x :=
  extend_trans_of_subset V y h x (subset_refl _)

private theorem meanDefined_extend {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (x : Pts h) :
    MeanDefined (extend (block y h) V) y h x ↔ MeanDefined V y h x := by
  have hG (Γ : Ords (offP h x)) : holG (extend (block y h) V) y h x Γ = holG V y h x Γ :=
    extend_stair V y h x (ordG h x Γ) (ordG_perm h x Γ) (subset_refl _)
  simp only [MeanDefined, extend_trans, hG]

theorem extend_plaq {n : ℕ} [NeZero n] {B : Set (Site n)} (V : Config N n)
    {μ ν : Fin 4} {x : Site n} (hx : PlaqIn B μ ν x) :
    plaq (extend B V) μ ν x = plaq V μ ν x := by
  obtain ⟨hx, hμ, hν, hμν⟩ := hx
  have hνμ : x + unit n ν + unit n μ ∈ B := by
    convert hμν using 1
    abel
  simp [plaq_eq, extend, hx, hμ, hν, hμν, hνμ]

private theorem path_ratio_bound {n : ℕ} [NeZero n] (V₀ V : Config N n)
    (hV₀ : V₀.IsGaugeField) (hV : V.IsGaugeField) (y : Site n) (h : ℕ) (x : Pts h)
    {α : ℝ} (hα : 0 ≤ α)
    (hClose : ∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α)
    (l : List (Fin 4)) (hl : l.Perm [0, 1, 2, 3]) :
    ‖((V.hol (stair y (offP h x) l 0) * (V₀.hol (stair y (offP h x) l 0))⁻¹ : GLN) : Mat)
      - 1‖ ≤ 4 * (h : ℝ) * α := by
  have hLen : (stair y (offP h x) l 0).length ≤ 4 * h := by
    rw [length_stair, (hl.map _).sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha (σ : Fin 4) : ((offP h x) σ).natAbs ≤ h := by
      exact_mod_cast AxialReference.natAbs_le (offP_inM h x) σ
    have h₀ := ha 0
    have h₁ := ha 1
    have h₂ := ha 2
    have h₃ := ha 3
    omega
  refine (hol_ratio hV hV₀ _ fun b hb => ?_).trans (mul_le_mul_of_nonneg_right ?_ hα)
  · obtain ⟨hb₁, hb₂⟩ := stair_ends_in_block y h x l hl b hb
    exact hClose b hb₁ hb₂
  · exact_mod_cast hLen

private theorem unitary_ratio_triangle (g g' u u' : GLN) (hg : IsU g) (hg' : IsU g')
    (hu : IsU u) (hu' : IsU u') :
    ‖((g * (g')⁻¹ : GLN) : Mat) - 1‖ ≤
      ‖((g * u⁻¹ : GLN) : Mat) - 1‖ + ‖((u * (u')⁻¹ : GLN) : Mat) - 1‖ +
        ‖((g' * (u')⁻¹ : GLN) : Mat) - 1‖ := by
  let a := g * u⁻¹
  let b := u * (u')⁻¹
  let c := g' * (u')⁻¹
  have ha : IsU a := hg.mul hu.inv
  have hb : IsU b := hu.mul hu'.inv
  have hc : IsU c := hg'.mul hu'.inv
  have he : g * (g')⁻¹ = (a * b) * c⁻¹ := by
    simp only [a, b, c, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [he]
  change ‖(((a * b) * c⁻¹ : GLN) : Mat) - 1‖ ≤ ‖(a : Mat) - 1‖ + ‖(b : Mat) - 1‖ + ‖(c : Mat) - 1‖
  have h₁ : ‖(((a * b) * c⁻¹ : GLN) : Mat) - 1‖ ≤ ‖((a * b : GLN) : Mat) - 1‖ + ‖(c : Mat) - 1‖ := by
    simpa only [norm_inv_sub_one' hc] using (norm_mul_sub_one_le (h := c⁻¹) (ha.mul hb))
  have h₂ : ‖((a * b : GLN) : Mat) - 1‖ ≤ ‖(a : Mat) - 1‖ + ‖(b : Mat) - 1‖ :=
    norm_mul_sub_one_le (h := b) ha
  linarith only [h₁, h₂]

theorem pair_ratio_bound {n : ℕ} [NeZero n] (V₀ V : Config N n)
    (hV₀ : V₀.IsGaugeField) (hV : V.IsGaugeField) (y : Site n) (h : ℕ) (x : Pts h)
    {β α : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound V₀ (block y h) β) (hα : 0 ≤ α)
    (hClose : ∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α)
    (l l' : List (Fin 4)) (hl : l.Perm [0, 1, 2, 3]) (hl' : l'.Perm [0, 1, 2, 3]) :
    ‖((V.hol (stair y (offP h x) l 0) * (V.hol (stair y (offP h x) l' 0))⁻¹ : GLN) : Mat)
       - 1‖ ≤ 6 * (h : ℝ) ^ 2 * β + 8 * (h : ℝ) * α := by
  let W := fun l => V.hol (stair y (offP h x) l 0)
  let W₀ := fun l => V₀.hol (stair y (offP h x) l 0)
  have hBase : ‖((W₀ l * (W₀ l')⁻¹ : GLN) : Mat) - 1‖ ≤ 6 * (h : ℝ) ^ 2 * β :=
    paths_pair_bound hV₀ hβ hP _ (AxialReference.inM_zero h) (offP_inM h x)
      (AxialReference.natAbs_le (offP_inM h x)) l l' hl hl'
  have hMove := path_ratio_bound V₀ V hV₀ hV y h x hα hClose l hl
  have hMove' := path_ratio_bound V₀ V hV₀ hV y h x hα hClose l' hl'
  change ‖((W l * (W₀ l)⁻¹ : GLN) : Mat) - 1‖ ≤ _ at hMove
  change ‖((W l' * (W₀ l')⁻¹ : GLN) : Mat) - 1‖ ≤ _ at hMove'
  have hDist := unitary_ratio_triangle (W l) (W l') (W₀ l) (W₀ l')
    (hol_isU hV _) (hol_isU hV _) (hol_isU hV₀ _) (hol_isU hV₀ _)
  refine hDist.trans ((add_le_add (add_le_add hMove hBase) hMove').trans_eq ?_)
  ring
/-- The manuscript's close-transport lemma on actual local fields, including existence
of the canonical means. The radius can be decreased to share it with the other estimates
for moves of the transports. -/
theorem retained_close_transports [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρG : ℝ, 0 < ρG → ρG ≤ ρ₀ → CloseTransportsAt G ρG := by
  obtain ⟨R, hR, hMain⟩ := LatticeKappa.close_transports G hG
  refine ⟨min R (1 / 65536), lt_min hR (by norm_num), ?_⟩
  intro ρG hρG hρ₀ n _ V₀ V y h α
  dsimp only
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  change 1 ≤ h → _ → BlockHolonomies.PlaqBoundHS V₀ (block y h)
    (ρG / (200 * Real.sqrt N * L ^ 2)) → _ → α ≤ ρG / (24 * Real.pi * L) → _
  intro hh hGField hP hαBond hαThreshold x
  have hL : 0 < L := by positivity
  have hLh : (h : ℝ) ≤ L := by
    dsimp only [L]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hy : y ∈ block y h := ⟨0, AxialReference.inM_zero h, (ofs_zero y).symm⟩
  have hy' : y + unit n 0 ∈ block y h := by
    refine ⟨Pi.single 0 1, ?_, ?_⟩
    · intro σ
      change -(h : ℤ) ≤ (Pi.single 0 1 : Fin 4 → ℤ) σ ∧
        (Pi.single 0 1 : Fin 4 → ℤ) σ ≤ (h : ℤ)
      by_cases hσ : σ = 0 <;> simp [hσ, hh]
    · simpa only [zero_add, ofs_zero] using (ofs1 y 0 0).symm
  have hα : 0 ≤ α := (norm_nonneg _).trans (hαBond ⟨y, 0, true⟩ hy hy')
  have hαL : L * α ≤ ρG := by
    have h := (le_div_iff₀ (by positivity : 0 < 24 * Real.pi * L)).1 hαThreshold
    have hπ : (1 : ℝ) ≤ 24 * Real.pi := by linarith [Real.pi_gt_three]
    calc L * α ≤ (24 * Real.pi) * (L * α) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (mul_nonneg hL.le hα)
      _ = α * (24 * Real.pi * L) := by ring
      _ ≤ ρG := h
  let β := ρG / (200 * L ^ 2)
  have hβ : 0 ≤ β := by positivity
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hCancel : Real.sqrt (N : ℝ) * (ρG / (200 * Real.sqrt N * L ^ 2)) = β := by
    dsimp only [β]
    field_simp [ne_of_gt hL, ne_of_gt hsN]
  have hβL : L ^ 2 * β ≤ ρG := by
    have heq : L ^ 2 * β = ρG / 200 := by
      dsimp only [β]
      field_simp [ne_of_gt hL]
    rw [heq]
    linarith only [hρG]
  let W₀ := extend (block y h) V₀
  let W := extend (block y h) V
  have hW₀ : IsGField G W₀ := extend_isGField fun b hb₁ hb₂ => (hGField b hb₁ hb₂).1
  have hW : IsGField G W := extend_isGField fun b hb₁ hb₂ => (hGField b hb₁ hb₂).2
  have hW₀P : PlaqBound W₀ (block y h) β := by
    intro μ ν z _ hz
    change ‖((plaq (extend (block y h) V₀) μ ν z : GLN) : Mat) - 1‖ ≤ β
    rw [extend_plaq V₀ hz, ← hCancel]
    exact (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP μ ν z hz) hsN.le)
  have hWClose : ∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y h →
      ‖((W.val b * (W₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α := by
    intro b hb₁ hb₂
    change ‖(((extend (block y h) V).val b * ((extend (block y h) V₀).val b)⁻¹ : GLN) : Mat)
      - 1‖ ≤ _
    rw [extend_val V b hb₁ hb₂, extend_val V₀ b hb₁ hb₂]
    exact hαBond b hb₁ hb₂
  have hPairRadius : 6 * (h : ℝ) ^ 2 * β + 8 * (h : ℝ) * α ≤ 1 / 2048 := by
    have h₁ : (h : ℝ) ^ 2 * β ≤ L ^ 2 * β :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg h) hLh 2) hβ
    have h₂ := mul_le_mul_of_nonneg_right hLh hα
    linarith only [h₁, h₂, hβL, hαL, hρ₀.trans (min_le_right R (1 / 65536))]
  have hMean₀ : MeanDefined W₀ y h x :=
    canonical_mean_of_pair_bound W₀ y h x fun l l' hl hl' =>
      (paths_pair_bound hW₀.gauge hβ hW₀P _ (AxialReference.inM_zero h) (offP_inM h x)
        (AxialReference.natAbs_le (offP_inM h x)) l l' hl hl').trans
        (by linarith only [hPairRadius, mul_nonneg (by positivity : 0 ≤ 8 * (h : ℝ)) hα])
  have hMean : MeanDefined W y h x :=
    canonical_mean_of_pair_bound W y h x fun l l' hl hl' =>
      (pair_ratio_bound W₀ W hW₀.gauge hW.gauge y h x hβ hW₀P hα hWClose l l' hl hl').trans
        hPairRadius
  have hρR := hρ₀.trans (min_le_left R (1 / 65536))
  obtain ⟨_, hZ⟩ := hMain W₀ W hW₀ hW y h β α hβ hα hW₀P (hβL.trans hρR)
    (hαL.trans hρR)
    (fun b h₁ h₂ => hWClose b h₁ h₂) (offP h x) (offP_inM h x)
    (by rw [P4_length]; norm_num) fullOrd fullOrd_perm i0 fullOrd_zero
    (trans W₀ y h x) ((isMeanOf_full_iff_G W₀ y h x _).2 hMean₀)
  obtain ⟨Z, hZg, hZeq, hZn⟩ := hZ (trans W y h x) ((isMeanOf_full_iff_G W y h x _).2 hMean)
  have hVW : trans W y h x = trans V y h x := extend_trans V y h x
  have hV₀W₀ : trans W₀ y h x = trans V₀ y h x := extend_trans V₀ y h x
  rw [hVW, hV₀W₀] at hZeq
  exact ⟨(meanDefined_extend V₀ y h x).1 hMean₀, (meanDefined_extend V y h x).1 hMean, Z, hZg, hZeq, hZn⟩

end RetainedCloseTransports
end CoreLean
