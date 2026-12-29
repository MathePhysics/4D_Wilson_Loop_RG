module

public import CoreLean.NearLocal
public import CoreLean.RetainedMinimiserComparisonTheorem
public import CoreLean.RetainedSupportAxialLocality
public import CoreLean.WilsonLoop.Core.BoundaryTransportField
public import CoreLean.WilsonLoop.Core.MinimiserComparisonDefs
public import CoreLean.WilsonLoop.Core.StationaryTest
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

@[expose] public section

/-!
# The averages of a gauged move of a field on a support

Part (iii) of `lem:localised-background` (Core, `BALABAN_CORE.tex`) for a move `(e^{ia₀A}U₀)^w` of a field `U₀` which is regular on a
support `W`, with the transformation `w` of `eq:moved-minimiser`: if the form is at most `t` in the units of the layers on the two blocks
which contain the ends of a bond `b` of `T^{(n)}`, then `‖Mⁿ((e^{ia₀A}U₀)^w)(b) Mⁿ(U₀)(b)⁻¹ - 1‖ ≤ C t`.

* `determiningBlockPlaquetteChart_of_support`: the plaquettes of `U₀` on the determining blocks of positive order.
* `exists_averaged_gauged_move`: the bound.
* `averaged_congr_of_blocks`: the average at a bond reads the field on its two blocks.
* `exists_comparison_averages`: the bound for two critical fields of nested sequences whose data differ by `e^{iB}`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RetainedGauge RetainedUnit AverageHolo
  PairConcrete RetainedAdmissiblePair WalkLocal RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The plaquettes of a field which is regular on a support, on the determining blocks of positive order. -/
theorem determiningBlockPlaquetteChart_of_support {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {W : Set Fine[S]} (hW : SupportCollar S W) {U₀ : Cfg[S]} {α : ℝ} (hα : 0 ≤ α)
    (hU : RetainedBaseFieldBounds hG W U₀ α) (p : BPt S) (hp : 1 ≤ p.val.1) : DeterminingBlockPlaquetteChart S p U₀ α := by
  refine determiningBlock_chart_plaquettes_local S p hp (by exact_mod_cast hRM) U₀ hα W (fun x hx hd => ?_) fun μ ν x _ hx => ?_
  · obtain h1 | h1 := hp.eq_or_lt
    · refine hW x p.val.2 ?_ (by rwa [h1])
      rw [h1]
      exact p.property.2.1.1
    · exact hW x (S.ef x) (S.Ω_anti (by omega) hx) (by rw [dist_self]; exact mul_nonneg zero_le_two (Lattices.sp_pos S.Lpos _).le)
  · exact (hU (p.val.1 - 1) ((Nat.sub_le _ _).trans p.property.1)).1 μ ν x
      ⟨⟨hx.1.1, S.mem_toDomSeq_Ω.2 hx.1.2⟩, ⟨hx.2.1.1, S.mem_toDomSeq_Ω.2 hx.2.1.2⟩,
        ⟨hx.2.2.1.1, S.mem_toDomSeq_Ω.2 hx.2.2.1.2⟩, ⟨hx.2.2.2.1, S.mem_toDomSeq_Ω.2 hx.2.2.2.2⟩⟩

/-- A product of three matrices near the identity. -/
theorem norm_mul_mul_sub_one_le_of_near {a b c : Mat} {x y z : ℝ} (ha : ‖a - 1‖ ≤ x) (hb : ‖b - 1‖ ≤ y) (hc : ‖c - 1‖ ≤ z)
    (hy1 : y ≤ 1) (hz1 : z ≤ 1) (h1 : ‖(1 : Mat)‖ ≤ 1) : ‖a * b * c - 1‖ ≤ 4 * x + 2 * y + z := by
  have hx : 0 ≤ x := (norm_nonneg _).trans ha
  have hy : 0 ≤ y := (norm_nonneg _).trans hb
  have near : ∀ (m : Mat) (s : ℝ), ‖m - 1‖ ≤ s → s ≤ 1 → ‖m‖ ≤ 2 := fun m s hm hs => by
    have := norm_add_le (m - 1) 1
    rw [sub_add_cancel] at this
    linarith only [this, hm, hs, h1]
  have hb2 := near b y hb hy1
  have hc2 := near c z hc hz1
  have e : a * b * c - 1 = (a - 1) * b * c + (b - 1) * c + (c - 1) := by noncomm_ring
  have e1 : ‖(a - 1) * b * c‖ ≤ x * 2 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ha hb2 (norm_nonneg _) hx)) hc2 (norm_nonneg _)
      (by positivity))
  have e2 : ‖(b - 1) * c‖ ≤ y * 2 := (norm_mul_le _ _).trans (mul_le_mul hb hc2 (norm_nonneg _) hy)
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith only [e1, e2, hc]

/-- **The averages of a gauged move** (`lem:localised-background`(iii)). -/
theorem exists_averaged_gauged_move [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM → ∀ (W : Set Fine[S]), SupportCollar S W →
      ∀ (U₀ : Cfg[S]) (α : ℝ), LatticeKappa.IsGField G U₀ → 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ c → RetainedBaseFieldBounds hG W U₀ α →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ c) →
      ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), n ≤ p₁.val.1 → n ≤ p₂.val.1 → twoBlocks S p₁ p₂ ⊆ W →
        (∀ x ∈ blockN S n y, S.ef x ∈ S.Δy p₁.val) → (∀ x ∈ blockN S n (y + unit _ μ), S.ef x ∈ S.Δy p₂.val) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ c → (∀ ρ x, x ∈ twoBlocks S p₁ p₂ → vectorBlockSpacing S x * ‖A ρ x‖ ≤ t) →
        let Z := moveC U₀ (aC S • A)
        ‖((averaged S (Z.gauge (principalAdmissibleTransformation S .mean U₀ Z)) n μ y * (averaged S U₀ n μ y)⁻¹ : GLN) : Mat) - 1‖
          ≤ C * t := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh one_pos
  obtain ⟨c₁, K, hc₁, hK, hMove⟩ := exists_averaged_move G hGc h hh
  set P := pairSizeConstant c₄ C₁ C₂ with hPdef
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity : 0 < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  set D := K + 24 * C₁ with hD
  have hD0 : 0 < D := by positivity
  set c := min (min (cSmall / 2) c₁) (min (1 / P) (1 / D)) with hc
  have k1 : c ≤ cSmall / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : c ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : c ≤ 1 / P := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : c ≤ 1 / D := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := lt_min (lt_min (by positivity) hc₁) (lt_min (by positivity) (by positivity))
  refine ⟨c, 6 * D, hc0, by positivity, ?_⟩
  intro S hSh hRM W hW U₀ α hU₀ hα hαc hB A hA n p₁ p₂ μ y hn₁ hn₂ hQW hy hy' t ht htc hAt Z
  have hn' : n ≤ S.k := hn₁.trans p₁.property.1
  set Q := twoBlocks S p₁ p₂ with hQ
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 : 0 < a0 S := a0_pos S
  have hsp : ∀ j : ℕ, sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := fun j => by simp [sp, a0]
  have h0 : moveC U₀ (aC S • (0 : Forms[S])) = U₀ := by
    funext ρ x
    simp only [moveC, smul_zero, Pi.zero_apply, expU_zero, one_mul]
  have hPA := (hPair S hSh U₀ 0 A α hα (hαc.trans (k1.trans (by linarith only [hcS]))) hU₀
    (determiningBlockPlaquetteChart_of_support hG hRM hW hα hB) fun ρ x =>
      ⟨by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity, (hA ρ x).trans k1⟩).1
  have hprin : principalAdmissibleTransformation S .mean U₀ Z = pairTransformation S U₀ 0 A := by
    funext x
    have h1 := hPA.principal x
    simp only [h0] at h1
    exact h1
  have hvb : ∀ (p : BPt S) x, S.ef x ∈ S.Δy p.val → vectorBlockSpacing S x = sp S.L S.k p.val.1 := fun p x hx =>
    determiningBlock_local_spacing S p x hx
  have hQn : ∀ x ∈ Q, S.ef x ∈ S.Ω n ∧ (S.L : ℝ) ^ n * a0 S ≤ vectorBlockSpacing S x := by
    have aux : ∀ (p : BPt S), n ≤ p.val.1 → ∀ x, S.ef x ∈ S.Δy p.val →
        S.ef x ∈ S.Ω n ∧ (S.L : ℝ) ^ n * a0 S ≤ vectorBlockSpacing S x := fun p hp x hx => by
      refine ⟨S.Ω_anti hp (RetainedSmallField.Δy_subset_Ω_of_det S p hx), ?_⟩
      rw [hvb p x hx, hsp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hp) ha0.le
    rintro x (hx | hx)
    · exact aux p₁ hn₁ x hx
    · exact aux p₂ hn₂ x hx
  have hscale : ∀ (ρ : Fin 4) (x : Fine[S]), x ∈ Q → (S.L : ℝ) ^ n * ‖(aC S • A) ρ x‖ ≤ t := fun ρ x hx => by
    have e : ‖(aC S • A) ρ x‖ = a0 S * ‖A ρ x‖ := by
      show ‖aC S • A ρ x‖ = _
      rw [norm_smul]
      congr 1
      simp [aC, abs_of_pos ha0]
    rw [e, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hQn x hx).2 (norm_nonneg _)).trans (hAt ρ x hx)
  have hαc' : α ≤ c := (le_mul_of_one_le_left hα (one_le_pow₀ hL1)).trans hαc
  have hQP : ∀ ρ ν x, x ∈ Q → x + unit _ ρ ∈ Q → x + unit _ ν ∈ Q → x + unit _ ρ + unit _ ν ∈ Q →
      hs (((plaq U₀ ρ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
    intro ρ ν x h0 h1 h2 h3
    have hin : ∀ z ∈ Q, z ∈ W ∩ S.toDomSeq.Ω n := fun z hz => ⟨hQW hz, S.mem_toDomSeq_Ω.2 (hQn z hz).1⟩
    refine ((hB n hn').1 ρ ν x ⟨hin _ h0, hin _ h1, hin _ h2, hin _ h3⟩).trans_eq ?_
    have e : a0 S / sp S.L S.k n = ((S.L : ℝ) ^ n)⁻¹ := by
      rw [hsp, mul_comm, div_mul_eq_div_div, div_self ha0.ne', one_div]
    rw [e, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  obtain ⟨hm, hAd⟩ := hMove S hSh n hn' Q U₀ hU₀ 0 (aC S • A) α 0 t hα (hαc'.trans k2) le_rfl hc₁.le ht (htc.trans k2) hQP
    (fun ρ x _ _ => by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]) (fun ρ x hx _ => hscale ρ x hx)
    μ y (fun x hx => Or.inl (hy x hx)) fun x hx => Or.inr (hy' x hx)
  have h0' : moveC U₀ (0 : Forms[S]) = U₀ := by
    funext ρ x
    simp only [moveC, Pi.zero_apply, smul_zero, expU_zero, one_mul]
  rw [h0'] at hm hAd
  have hC₁t : 0 ≤ C₁ * t := by positivity
  have hKt : 0 ≤ K * t := by positivity
  -- the transformation at the two ends
  have hu : ∀ (p : BPt S), (∀ x, S.ef x ∈ S.Δy p.val → x ∈ Q) → ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
      ‖(pairTransformation S U₀ 0 A x : Mat) - 1‖ ≤ 12 * C₁ * t ∧
      ‖(((pairTransformation S U₀ 0 A x)⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * t := by
    intro p hpQ x hx
    rcases Nat.eq_zero_or_pos p.val.1 with hp | hp
    · rw [hPA.scale_zero p hp x hx, _root_.inv_one, Units.val_one, sub_self, norm_zero]
      have : 0 ≤ 12 * C₁ * t := by linarith only [hC₁t]
      exact ⟨this, this⟩
    · have s1 : admissibleBlockFieldSize S p A ≤ t := admissibleBlockFieldSize_le ht fun ρ z h0 _ => by
        rw [← hvb p z h0]; exact hAt ρ z (hpQ _ h0)
      have s2 : admissibleBlockFieldSize S p (0 : Forms[S]) ≤ 0 := admissibleBlockFieldSize_le le_rfl fun ρ z _ _ => by
        rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      have hPt : P * admissibleBlockFieldSize S p A ≤ 1 := by
        have := (le_div_iff₀ hP0).1 ((s1.trans htc).trans k3); linarith only [this]
      obtain ⟨h1, h2, -⟩ := hPA.size p hp hPt ((mul_nonpos_of_nonneg_of_nonpos hP0.le s2).trans zero_le_one) x hx
      have h3 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 12 * C₁)
      exact ⟨h1.trans h3, h2.trans h3⟩
  have hu₁ := hu p₁ (fun x hx => Or.inl hx) _ (hy _ (ups_mem_blockN S hn' y))
  have hu₂ := hu p₂ (fun x hx => Or.inr hx) _ (hy' _ (ups_mem_blockN S hn' (y + unit _ μ)))
  have hDt : D * t ≤ 1 := by
    have := (le_div_iff₀ hD0).1 (htc.trans k4); linarith only [this]
  set m := averaged S U₀ n μ y with hmdef
  set g₁ := pairTransformation S U₀ 0 A (SFCov.ups (hS S) S.mT S.k n y) with hg₁
  set g₂ := pairTransformation S U₀ 0 A (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)) with hg₂
  have hconj : ‖((m * g₂⁻¹ * m⁻¹ : GLN) : Mat) - 1‖ ≤ 24 * C₁ * t := by
    have e1 := hAd (((g₂⁻¹ : GLN) : Mat) - 1)
    rw [← Ad_sub_one m ((g₂⁻¹ : GLN) : Mat)] at e1
    refine e1.trans ?_
    linarith only [hu₂.2]
  have hav : averaged S (Z.gauge (principalAdmissibleTransformation S .mean U₀ Z)) n μ y = g₁ * averaged S Z n μ y * g₂⁻¹ := by
    rw [hprin]
    exact congrFun (congrFun (SFCov.Mpow_gauge (hS S) S.mT S.k Z (pairTransformation S U₀ 0 A) n hn') μ) y
  have e : ((averaged S (Z.gauge (principalAdmissibleTransformation S .mean U₀ Z)) n μ y * m⁻¹ : GLN) : Mat) =
      (g₁ : Mat) * ((averaged S Z n μ y * m⁻¹ : GLN) : Mat) * ((m * g₂⁻¹ * m⁻¹ : GLN) : Mat) := by
    rw [hav, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  rw [e]
  refine (norm_mul_mul_sub_one_le_of_near hu₁.1 hm hconj ?_ ?_ norm_one.le).trans ?_
  · refine le_trans ?_ hDt; rw [hD]; linarith only [hC₁t]
  · refine le_trans ?_ hDt; rw [hD]; linarith only [hKt]
  · rw [hD]; linarith only [hC₁t, hKt]

/-- The average at a bond of `T^{(n)}` reads the field on the two blocks of the bond. -/
theorem averaged_congr_of_blocks [NeZero N] (S : SeqDom) (hmT : 2 ≤ S.mT) {n : ℕ} (hn : n ≤ S.k) {Q : Set Fine[S]} {μ : Fin 4}
    {y : Level[S, n]} (hy : blockN S n y ⊆ Q) (hy' : blockN S n (y + unit _ μ) ⊆ Q) {F F' : Cfg[S]}
    (hF : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → F ρ x = F' ρ x) : averaged S F n μ y = averaged S F' n μ y := by
  obtain _ | d := n
  · exact hF μ y (hy (ups_mem_blockN S hn y)) (hy' (ups_mem_blockN S hn (y + unit _ μ)))
  · refine RetainedSmallField.averaged_region_congr S hmT hn μ y F F' fun ρ x h1 h2 => hF ρ _ (img_mem_of_blocks S hn hy hy' h1) ?_
    have h3 := img_mem_of_blocks S hn hy hy' h2
    rwa [img_add_single'] at h3

/-- **`lem:localised-background`(i), (iii), for the averages of the base as data**: `U` is a critical field of a sequence `S` on a support
`W₁`, `T` a sequence with smaller domains and the support `W₀`, `V₀` the averages of `U` on the layers of `T`, and `X` a critical field of `T`
on `W₀` for the data `e^{iB}V₀` in the axial gauge of `U`. At a bond of `T^{(n)}` whose blocks lie in cells of `T` of order at least `n` and at
a weighted distance of at least `d` from the support of `B`, the averages of the order `n` of `X` and of `U` differ by at most
`C e^{-δd/2} ‖B‖`. -/
theorem exists_comparison_averages [NeZero N] (R : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (mMin : ℕ) :
    ∃ (m₁ R₁ R₂ : ℕ) (a₀ εMax B₃ r δ ϱ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < a₀ ∧ 0 < εMax ∧ 1 ≤ B₃ ∧ 0 < r ∧ 0 < δ ∧ 0 < C ∧
    ∀ (S T : SeqDom), T.L = R.L → (hL : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      T.mM = m₁ → R₂ ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT → ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (W₁ : Set Fine[S]) (W₀ : Set (Tor (ellT T.L T.mT))), RetainedSupportWideCollar T m₁ R₂ W₀ →
      SupportCollar S W₁ → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∃ C : Set (Tor (ellT T.L T.mT)), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ U : SupportedConfig S W₁ N, SupportedRegularField S hG W₁ U a₀ → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εMax → SupportedRegularData T W V₀ ε →
    ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    ∀ X : SupportedConfig T W N, X ∈ SupportedDataFibre T W (retainedBackgroundMovedData V₀ B) →
      SupportedRegularField T hG W X a₀ → SupportedCriticalField T hG W X →
      InAxialGauge T .mean U' (supportedConfigValue T W X) →
    ∀ (n : ℕ) (p₁ p₂ : BPt T) (μ : Fin 4) (y : Level[T, n]), n ≤ p₁.val.1 → n ≤ p₂.val.1 → twoBlocks T p₁ p₂ ⊆ W →
      (∀ x ∈ blockN T n y, T.ef x ∈ T.Δy p₁.val) → (∀ x ∈ blockN T n (y + unit _ μ), T.ef x ∈ T.Δy p₂.val) →
    ∀ d : ℝ, 0 ≤ d →
      (∀ x ∈ twoBlocks T p₁ p₂, ∀ c, B c ≠ 0 → d ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
      ‖((averaged T (supportedConfigValue T W X) n μ y * (averaged T U' n μ y)⁻¹ : GLN) : Mat) - 1‖ ≤
        C * (Real.exp (-(δ / 2) * d) * ‖B‖) := by
  classical
  have hh : 1 ≤ hS R := by
    change 1 ≤ (R.L - 1) / 2
    have := R.three_le_L; omega
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, r, δ, B₆, ϱ, Ctm, hm₁, hm₂, hR₁, hR₂, haV0, -,
      hεMax, -, hB₃, hr, hδ,
    hB₆, -, hCmp⟩ := retained_minimiser_comparison_and_two_moves R hG hGc hconn mMin le_rfl one_pos
  obtain ⟨cA, CA, hcA, hCA, hAvg⟩ := exists_averaged_gauged_move hG hGc (hS R) hh
  obtain ⟨cX, hcX, hAx⟩ := retained_support_axial_chart G hG hGc (hS R) hh
  have hLp : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  set K := 16 * (B₆ + 48 * Real.exp (4 * δ)) * (R.toContSeq).c1 (1 / 2) δ with hK
  have hc1 : 0 < (R.toContSeq).c1 (1 / 2) δ := by
    unfold Summation.ContSeq.c1
    have : (0 : ℝ) < R.toContSeq.L := hLp
    positivity
  have hK0 : 0 < K := by positivity
  set a₀ := min aV0 (min cX cA / (R.L : ℝ) ^ 2) with ha₀
  have ha₀0 : 0 < a₀ := lt_min haV0 (div_pos (lt_min hcX hcA) (by positivity))
  have ha₀c : (R.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (R.L : ℝ) ^ 2)).1 (min_le_right aV0 (min cX cA / (R.L : ℝ) ^ 2))
    rw [mul_comm]; exact this
  refine ⟨m₁, R₁, R₂, a₀, min εMax (a₀ / B₃), B₃, min r (cA / K), δ, ϱ, CA * K, hm₁, hm₂, hR₁, hR₂, ha₀0,
    lt_min hεMax (by positivity), hB₃, lt_min hr (by positivity), hδ, by positivity, ?_⟩
  intro S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀ hW hW₁ hRM₁ hGrid U hReg hCrit e W U' V₀ hNest hSub ε hε hεMax' hData B hBlie hBr
    X hXdata hXreg hXcrit hXax n p₁ p₂ μ y hn₁ hn₂ hQW hy hy' d hd hdist
  have hhT : hS T = hS R := by unfold hS; rw [hTL]
  obtain ⟨Ω, Z, U₀, hΩ, D, F₀, -, -, hC, -, -, hOrb⟩ := hCmp S T hTL hL hk hT hM hRT hLarge hϱ W₁ W₀
      hW hW₁ hRM₁ hGrid U
    (retained_supported_regularField_mono hG S W₁ U (min_le_left _ _) hReg) hCrit hNest hSub ε hε (hεMax'.trans (min_le_left _ _)) hData
  replace hOrb := (hOrb B (hBr.trans (min_le_left _ _)) hBlie).2.1
  obtain ⟨-, hU'reg, hU₀, hMove⟩ := hC
  subst hU₀
  obtain ⟨-, -, hDecay, hReal⟩ := hMove B (fun c => G.lie_subset_lieC (hBlie c)) (hBr.trans (min_le_left _ _))
  obtain ⟨hCmin, hCax⟩ := hReal hBlie
  have hRgeom : T.L * (20 + 5 * R₁) + 6 ≤ R₂ := by rwa [hTL]
  have hR2 : 2 * T.L ≤ T.R := by
    have : 2 * T.L ≤ T.L * (20 + 5 * R₁) := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM := hR2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hcol : SupportCollar T W := fun x z hz hx => by
    by_contra hxW
    refine absurd (hx.trans ?_) (not_le.2 (hW (T.ef x) hxW z hz))
    refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos T.Lpos _).le
    have h1 : 2 ≤ R₂ * T.L ^ m₁ := (by omega : 2 ≤ R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    exact_mod_cast h1
  have hmT : 2 ≤ T.mT := by
    have h1 : T.L ^ T.mM < T.L ^ T.mT := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num)) hLarge
    have h2 := (Nat.pow_lt_pow_iff_right (by have := T.three_le_L; omega)).1 h1
    omega
  -- the base
  have hU'G : LatticeKappa.IsGField G U' := fun i x => by
    have h1 := supportedConfigValue_isGField S G W₁ U hReg.1 i (e.symm ▸ x)
    rwa [← comparison_cast_config_apply e (supportedConfigValue S W₁ U) i x] at h1
  have hαb : B₃ * ε ≤ a₀ := by
    have := (le_div_iff₀ hB₃p).1 (hεMax'.trans (min_le_right _ _)); linarith only [this]
  have hU'reg' := retained_supported_regularField_mono hG T W _ hαb hU'reg
  have hbounds := retained_support_bounds_of_restriction hG T W U' hU'reg'
  have hTc : (T.L : ℝ) ^ 2 * a₀ ≤ min cX cA := by rw [hTL]; exact ha₀c
  -- `X` is the moved field
  set A := retainedSupportMovedForm hG W Ω hΩ U' V₀ D F₀ B with hA
  set Y := moveC U' (aC T • A) with hYdef
  set F := Y.gauge (principalAdmissibleTransformation T .mean U' Y) with hFdef
  set P := supportedConfigValue T W (restrictSupport T W U') with hP
  have hXmin := hOrb.minimum_of_critical X hXdata (retained_supported_regularField_mono hG T W X (min_le_left _ _) hXreg) hXcrit
  have hXX : restrictSupport T W (supportedConfigValue T W X) = X := support_config_restrict T W X
  have hEq : restrictSupport T W (supportedConfigValue T W X) = restrictSupport T W F := by
    refine hOrb.axial_minimum_unique W hcol hRM P (supportedConfigValue T W X) F
      (hAx T hhT hRM W hcol _ a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hU'reg') ?_ ?_ hCmin ?_ ?_
    · rw [hXX]
      exact hAx T hhT hRM W hcol X a₀ ha₀0.le (hTc.trans (min_le_left _ _)) hXreg
    · rw [hXX]; exact hXmin
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hXax
    · exact retained_support_axial_congr W hcol hRM U' P _ _ (support_config_restrict T W _).symm rfl hCax
  have hav : averaged T (supportedConfigValue T W X) n μ y = averaged T F n μ y :=
    averaged_congr_of_blocks T hmT (hn₁.trans p₁.property.1) (Q := twoBlocks T p₁ p₂) (fun x hx => Or.inl (hy x hx))
      (fun x hx => Or.inr (hy' x hx)) fun ρ x h1 h2 => congrFun hEq ⟨(ρ, x), hQW h1, hQW h2⟩
  -- the size of the form
  have hform : ∀ ρ x (s : ℝ), 0 ≤ s → (∀ c, B c ≠ 0 → s ≤ T.dF (SmallFieldBlocks.bc T.toDomSeq x) (BlockFormDirichlet.LayerBump.initialFine T c)) →
      vectorBlockSpacing T x * ‖A ρ x‖ ≤ K * (Real.exp (-(δ / 2) * s) * ‖B‖) := by
    intro ρ x s hs hsd
    obtain ⟨h1, h2⟩ := hDecay ⟨SmallFieldBlocks.bc T.toDomSeq x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩⟩ x rfl
    have h3 := h1.trans h2
    have hva : vectorBlockSpacing T x = sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := by
      rw [SmallFieldBlocks.sc_bc, vectorBlockSpacing]
      simp [sp, a0, mul_comm]
    rw [hva]
    have ha : 0 < sp T.L T.k (T.toDomSeq.sc (SmallFieldBlocks.bc T.toDomSeq x)) := Lattices.sp_pos T.Lpos _
    have h4 := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => A i x) ρ) ha.le
    refine h4.trans (le_trans ?_ (h3.trans ?_))
    · refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_ <;> positivity
    · rw [SFBounds.c1_congr hTL, mul_assoc, ← hK]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      by_cases hB0 : ∃ c, B c ≠ 0
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h5 : s ≤ retainedDirectionDistance T (Finset.univ.filter fun c => B c ≠ 0) (SmallFieldBlocks.bc T.toDomSeq x) := by
          obtain ⟨c, hc⟩ := hB0
          refine le_csInf ⟨_, c, by simpa using hc, rfl⟩ ?_
          rintro _ ⟨c', hc', rfl⟩
          exact hsd c' (by simpa using hc')
        have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hδ).le
        linarith only [h6]
      · have h5 : B = 0 := funext fun c => by_contra fun hc => hB0 ⟨c, hc⟩
        rw [h5, norm_zero, mul_zero, mul_zero]
  have hsmall : ∀ s : ℝ, 0 ≤ s → K * (Real.exp (-(δ / 2) * s) * ‖B‖) ≤ cA := fun s hs => by
    have h1 : Real.exp (-(δ / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (half_pos hδ).le hs; linarith only [this])
    have h2 := (le_div_iff₀ hK0).1 (hBr.trans (min_le_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg B) h1) hK0.le
    linarith only [h2, h3]
  rw [hav, mul_assoc CA]
  refine hAvg T hhT hRM W hcol U' a₀ hU'G ha₀0.le (hTc.trans (min_le_right _ _)) hbounds A
    (fun ρ x => (hform ρ x 0 le_rfl fun c _ => T.dF_nonneg _ _).trans (hsmall 0 le_rfl)) n p₁ p₂ μ y hn₁ hn₂ hQW hy hy' _ (by positivity)
    (hsmall d hd) fun ρ x hx => hform ρ x d hd (hdist x hx)

end CoreLean.WilsonLoop
