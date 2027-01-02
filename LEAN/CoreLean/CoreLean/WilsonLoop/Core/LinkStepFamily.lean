module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.MovedConfigAverages
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.PairLayerAverages

/-!
# One link for a family of data

The data of a link are small moves of regular data, holomorphic along the segment from `-i` to `i`, and real at the real members. Then the configuration of the link is a small move of the minimal configuration, and its averages have the same properties at every bond which meets `Ω_i`.

## Main statements

* `DomainSeq.exists_isMoveOn_averages_of_isComplexMoveOn`: the averages of a small complex move of a gauge field.
* `MinimiserConstants.IsMinimalOrbit.exists_linkStep_family`: one link for a family.

## References

* Core, `def:plain-chain`, `prop:chain-membership`(iii), `lem:average-domain`(ii), `prop:relative-average-order`(vi).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Finset AverageHolo
open scoped Topology Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a small complex move of a gauge field** (Core, `prop:relative-average-order`(vi), `lem:average-domain`(ii)): there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G`, and `L` only, such that for a configuration `W = e^{ia₀A}U₀` with the conditions `IsComplexMoveOn` with the constant `ρ ≤ c` on `T ∩ Ω_i` in the unit `a_i` for all `i`, the average `M^i(W)` is a move of `M^i(U₀)` by at most `Kρ` at every bond of `T^{(i)}` which meets `Ω_i` and whose blocks lie in `T`. -/
theorem DomainSeq.exists_isMoveOn_averages_of_isComplexMoveOn (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {T : Finset (Site S.size)} {U₀ : GField G S.size} {A H : Form1 N S.size} {W : Config N S.size} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ c →
      (∀ i ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing i) (T ∩ D.Ω i) U₀ A H (fun _ ↦ 1) W) → ∀ {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}, b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ T →
      G.IsMoveOn {b} ((Data.averages hr U₀).toComplex i) (K * ρ) (S.complexAverages W i) := by
  obtain ⟨c, K, hc, hK, H₁⟩ := exists_isMoveOn_fieldAverage_bondCells (N := N) (G := G) hr hG L
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hL₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL
  have hL₃ : (L : ℝ) ≤ (L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hL) hL
  refine ⟨c / (L : ℝ) ^ 2, K * L + 1, by positivity, le_add_of_nonneg_left (by positivity), ?_⟩
  intro S hS hmT e he R D hRM T U₀ A H W ρ hρ hρc hmv i hi b hb hbT
  rw [le_div_iff₀ (by positivity)] at hρc
  -- the blocks of the bond lie in the domain of the order below
  have hi' : i - 1 ≤ S.k := (Nat.sub_le i 1).trans hi
  have hbΩ : S.bondCells hi b ⊆ D.Ω (i - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [Nat.zero_sub, D.Ω_zero]
      exact subset_univ _
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact D.bondCells_subset_Ω_of_mem_bondsMeeting hRM hi le_rfl hb
  have h := hmv (i - 1) hi'
  have hsub : S.bondCells hi b ⊆ T ∩ D.Ω (i - 1) := subset_inter hbT hbΩ
  have hsp : S.spacing i ≤ L * S.spacing (i - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · exact le_mul_of_one_le_left (S.spacing_pos 0).le hL
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, S.spacing_succ, hS]
  have hsp₀ : 0 < S.spacing (i - 1) := S.spacing_pos _
  have hrat : (S.spacing 0 / S.spacing (i - 1)) ^ 2 ≤ (L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le hsp₀.le) ?_ 2
    rw [← mul_div_assoc, div_le_div_iff₀ hsp₀ (S.spacing_pos i)]
    calc S.spacing 0 * S.spacing i ≤ S.spacing 0 * (L * S.spacing (i - 1)) := mul_le_mul_of_nonneg_left hsp (S.spacing_pos 0).le
      _ = L * S.spacing 0 * S.spacing (i - 1) := by ring
  have key := H₁ hS hmT (hn := hi) (U := U₀) (A := A) (T := {b}) (α := ρ * (L : ℝ) ^ 2) (t := L * ρ) (by positivity) hρc ((mul_le_mul_of_nonneg_right hL₃ hρ).trans ((mul_comm _ _).trans_le hρc)) (fun b' hb' ↦ ?_) fun b' hb' d hd ↦ ?_
  · intro b' hb'
    obtain rfl := mem_singleton.1 hb'
    obtain ⟨Y, hY, hYn, hYe⟩ := key b' (mem_singleton_self b')
    refine ⟨Y, hY, hYn.trans (by linarith only [hρ]), ?_⟩
    have e₁ : S.complexAverage i hi W b'.1 b'.2 = S.complexAverage i hi (moveC U₀.toConfig ((S.spacing 0 : ℂ) • A)) b'.1 b'.2 :=
      Scales.complexAverage_congr (fun d hd ↦ by
        have e : (moveC U₀.toConfig ((S.spacing 0 : ℂ) • A)).gauge (fun _ ↦ 1) = moveC U₀.toConfig ((S.spacing 0 : ℂ) • A) := Config.gauge_one _
        exact (h.eqOn d (bondsIn_mono hsub hd)).trans (congrFun (congrFun e d.1) d.2))
    have e₂ : (Data.averages hr U₀).toComplex i b'.1 b'.2 = (fieldAverage S hr i hi U₀).toConfig b'.1 b'.2 := by
      rw [Data.toComplex_apply, Data.averages_apply_of_le hr U₀ hi]
      rfl
    rw [Scales.complexAverages_of_le (S := S) W hi, e₁, hYe, e₂]
  · obtain rfl := mem_singleton.1 hb'
    refine (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn (by positivity)).2 fun q hq ↦ (h.plaq_le q (plaquettesIn_mono hsub hq)).trans ?_
    calc ρ * (S.spacing 0 / S.spacing (i - 1)) ^ 2 ≤ ρ * ((L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2) := mul_le_mul_of_nonneg_left hrat hρ
      _ = ρ * (L : ℝ) ^ 2 * (S.spacing 0 / S.spacing i) ^ 2 := by ring
  · obtain rfl := mem_singleton.1 hb'
    obtain ⟨h₁, h₂⟩ := h.base_le d (bondsIn_mono hsub hd)
    refine ⟨h₁, (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hL)

/-- **One link for a family of data** (Core, `def:plain-chain`, `def:chain-pair`(ii), `prop:chain-membership`(iii)): there are `c > 0`, `ϱ`, and `A ≥ 1`, depending on the numbers of the minimisers only, with the following property. Let `Z` be the centre at regular data with the constant `0 < ε ≤ c`, and let the data `V(z)` be moves of them by at most `η ≤ ε/18` on the segment from `-i` to `i`, holomorphic there, and real at the real `z` near zero. Then the minimisers at `V(z)` are moved configurations of the field of `Z` with the bounds `Aη`, and at every bond of `T^{(i)}` which meets `Ω_i` and whose blocks lie in `W` their averages are moves of those of this field by at most `Aη`, holomorphic on the segment, and real at the real `z` near zero. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_linkStep_family [ConnectedSpace G.carrier] {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 < ε → ε ≤ c →
      ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {η : ℝ}, 0 ≤ η → 18 * η ≤ ε → ∀ {V : ℂ → ComplexData N S},
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V (y * Complex.I) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, AnalyticAt ℂ (fun z ↦ (V z i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, V x i b.1 b.2 ∈ G.carrier) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, D.IsMovedConfig Z.field (A * η) (A * η) (D.centredMinimiser hG W.sites Z (V (y * Complex.I)))) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → G.IsMoveOn {b} ((Data.averages hr Z.field).toComplex i) (A * η) (S.complexAverages (D.centredMinimiser hG W.sites Z (V (y * Complex.I))) i) ∧ AnalyticAt ℂ (fun z ↦ (S.complexAverages (D.centredMinimiser hG W.sites Z (V z)) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      ∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → S.complexAverages (D.centredMinimiser hG W.sites Z (V x)) i b.1 b.2 ∈ G.carrier := by
  obtain ⟨c₁, ϱ, C₁, hc₁, -, H₁⟩ := hK.exists_analytic_centredMinimiser hS
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨c₃, K₃, hc₃, hK₃, H₃⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) (G := G) hG L
  obtain ⟨c₄, hc₄, H₄⟩ := exists_fieldAverage_extend_eq_complexAverage (N := N) (G := G) hr L
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 1 ≤ Kd.Cd' := Kd.one_le_Cd'
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hq₁ : 0 ≤ C₂ * Kd.B₆ := mul_nonneg (zero_le_one.trans hC₂) hB₆
  have hq₂ : 0 ≤ K₃ * (Kd.B₆ + C₂ * Kd.B₆) := mul_nonneg (zero_le_one.trans hK₃) (add_nonneg hB₆ hq₁)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min c₁ c₂) (min (min c₃ c₄) K.a₁v) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hmc₁ : m ≤ c₁ := by rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hmc₂ : m ≤ c₂ := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hmc₃ : m ≤ c₃ := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmc₄ : m ≤ c₄ := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hma : m ≤ K.a₁v := by rw [hm]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + Kd.Cd' + K.B₃ + (Kd.B₆ + C₂ * Kd.B₆) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by linarith only [hQ, hCd', hB₃, hB₆, hq₁]
  refine ⟨m / Q, ϱ, 1 + (Kd.B₆ + C₂ * Kd.B₆) + K₃ * (Kd.B₆ + C₂ * Kd.B₆), div_pos hm₀ hQ₀, by linarith only [hB₆, hq₁, hq₂], ?_⟩
  intro S hmT e he R _ D hD hϱ hMe hR heM₁ W ε hε hεc V₀ Z hV₀ hZ η hη hηε V hmv han hre
  have hQε : Q * ε ≤ m := by rw [mul_comm]; exact (le_div_iff₀ hQ₀).1 hεc
  have hk (k : ℝ) (h : k ≤ Q) : k * ε ≤ m := (mul_le_mul_of_nonneg_right h hε.le).trans hQε
  have k₁ : 1 * ε ≤ m := hk 1 (by linarith only [hQ, hCd', hB₃, hB₆, hq₁])
  have k₂ : Kd.Cd' * ε ≤ m := hk Kd.Cd' (by linarith only [hQ, hB₃, hB₆, hq₁])
  have k₃ : K.B₃ * ε ≤ m := hk K.B₃ (by linarith only [hQ, hCd', hB₆, hq₁])
  have k₄ : (Kd.B₆ + C₂ * Kd.B₆) * ε ≤ m := hk (Kd.B₆ + C₂ * Kd.B₆) (by linarith only [hQ, hCd', hB₃])
  have hηε' : η ≤ ε := by linarith only [hη, hηε]
  have k₅ : (Kd.B₆ + C₂ * Kd.B₆) * η ≤ m := (mul_le_mul_of_nonneg_left hηε' (add_nonneg hB₆ hq₁)).trans k₄
  have hB₆η : 0 ≤ Kd.B₆ * η := mul_nonneg hB₆ hη
  have hCBη : 0 ≤ C₂ * Kd.B₆ * η := mul_nonneg hq₁ hη
  have hKη : 0 ≤ K₃ * (Kd.B₆ + C₂ * Kd.B₆) * η := mul_nonneg hq₂ hη
  have hCdε : Kd.Cd' * ε ≤ K.a₁v := k₂.trans hma
  have H := (hK.minimiserHyp hD W).toMinimiserUniquenessHyp
  have hreg : restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) := by
    rw [hZ.restrict_field]
    exact H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hε.le (Kd.le_of_Cd'_mul_le hε.le hCdε) hV₀
  have hmoved (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : D.IsMovedConfig Z.field (Kd.B₆ * η) (C₂ * (Kd.B₆ * η)) (D.centredMinimiser hG W.sites Z (V (y * Complex.I))) :=
    (H₂ hmT hD hMe hR W hε.le hCdε (k₃.trans hmc₂) hV₀ hZ hη (hηε'.trans (le_mul_of_one_le_left hε.le hCd)) (by linarith only [hηε', k₁, hmc₂]) (by linarith only [k₅, hmc₂, hCBη]) (hmv y hy)).2
  obtain ⟨-, h₁, h₂, -⟩ := H₁ hmT hD hϱ hMe hR W hε (by linarith only [k₁, hmc₁]) hV₀ hZ hη hηε hmv han hre
  refine ⟨fun y hy ↦ ?_, fun y hy i hi b hb hbW ↦ ⟨?_, h₁ y hy i hi b hb hbW⟩, h₂⟩
  · obtain ⟨F, w, hF, g₁, g₂, g₃⟩ := hmoved y hy
    exact ⟨F, w, hF, fun μ x ↦ (g₁ μ x).trans (by linarith only [hη, hCBη, hKη]), fun ν μ x ↦ (g₂ ν μ x).trans (by linarith only [hη, hCBη, hKη]), fun x ↦ (g₃ x).trans (by linarith only [hη, hB₆η, hKη])⟩
  · have h := (H₃ hD.L_eq hmT D H.two_mul_L_le (W := W.sites) (U₀ := Z.field) (α := K.B₃ * ε) (mul_nonneg hB₃.le hε.le) (k₃.trans hmc₃) hreg hB₆η (by linarith only [hCBη]) (by linarith only [k₅, hmc₃]) (hmoved y hy) hi (T := {b})
      (fun b' hb' ↦ by obtain rfl := mem_singleton.1 hb'; exact ⟨hb, hbW⟩)).2
    have e : (Data.averages hr Z.field).toComplex i b.1 b.2 = S.complexAverage i hi Z.field.toConfig b.1 b.2 := by
      have e₁ := H₄ hD.L_eq D H.two_mul_L_le hG (mul_nonneg hB₃.le hε.le) (k₃.trans hmc₄) hreg (F := Z.field) rfl Z.field hi b hb hbW
      rw [← e₁, Data.toComplex_apply, ← Data.averages_apply_of_le hr _ hi]
      exact congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (Data.averages_apply_congr_of_restrict_eq (restrict_extend _ _).symm hi hbW)
    intro b' hb'
    obtain rfl := mem_singleton.1 hb'
    obtain ⟨Y, hY, hYn, hYe⟩ := h b' (mem_singleton_self b')
    refine ⟨Y, hY, hYn.trans ?_, by rw [Scales.complexAverages_of_le (S := S) _ hi, hYe, e]⟩
    have e' : K₃ * (Kd.B₆ * η + C₂ * (Kd.B₆ * η)) = K₃ * (Kd.B₆ + C₂ * Kd.B₆) * η := by ring
    rw [e']
    linarith only [hη, hB₆η, hCBη]

end CoreLean.WilsonLoop

end
