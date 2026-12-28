module

public import CoreLean.RetainedUnitLatticeStageC
public import CoreLean.UnitLatticeSupportSide
public import CoreLean.SeqDomExponents

@[expose] public section

/-! # `thm:unit-lattice`(i): the positivity at the background, with every input discharged

The background is given on a support `W` (BALABAN_CORE.tex, "The support of the step"): its values lie in `G`, it is `1` off
the bonds of `W`, the bounds `eq:base-field-bounds` hold on `W`, and `W` contains the neighbourhood of the Dirichlet domain
`Ω_D` of `lem:plaquette-fields`. The constants are chosen once and in this order: the operators at the background
(`unit_side_on_support`), the regional averages, and the step theorems of the circulations and of the pairs. The torus needs
no condition beyond `M ≤ L^{m_T}` of `def:sequence`: the threshold is `M₁ = L^{m₁+3}`, so that the reblock to the block size
`L^{m₁}` fits ten times into the torus (`SeqDom.ten_mul_pow_lt_pow_mT`). The statements for a background which is regular on
the torus are the case `W = 𝕋`. -/

open scoped Matrix.Norms.L2Operator Matrix


namespace CoreLean

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
lemma hS_eq_of_L {S R₀ : SeqDom} (h : S.L = R₀.L) : hS S = hS R₀ := by
  unfold SequenceAverages.hS; rw [h]

open Classical in
/-- **`thm:unit-lattice`(i) at a background on a support**: there are `M₁, ϱ` (the setting's constants), `m₁, R₁` (the size of
the neighbourhood), and `γ₁ > 0`, `a₉ > 0`, depending on `L`, `G`, and the radius `r_M` of the coordinate setting only, such
that for every step with `M ≥ M₁`, `RM ≥ ϱ`, `Ω_{n+2} = ∅`, a wide Dirichlet domain of cells containing the
`3a_{n+1}`-neighbourhood of `Ω_{n+1}`, a support `W` which contains the neighbourhood of `Ω_D`, a background `U` with values in
`G`, equal to `1` off the bonds of `W`, which satisfies `eq:base-field-bounds` on `W` with `α₀ > 0`, `Mα₀ ≤ a₉`, and the
coordinate setting `σ` with `V^{(n)} = M^n(U)`, every `B` with values in `𝔤`, vanishing off `𝖻(𝒪)`, with `Q̃B = 0` on
`𝖼(𝒪)`, satisfies `re⟨B, Δ^{(n)}B⟩ ≥ γ₁Σ_{𝖻(𝒪)}|B(b)|²`. -/
theorem unit_lattice_i_bg_support (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ m₁ R₁ : ℕ) (ϱ γ₁ a₉ : ℝ), 0 < γ₁ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ W : Set (Site (SequenceAverages.N0 S)), RetainedBaseNeighbourhood (oldSeq S n) m₁ R₁ ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → LatticeKappa.IsGField G U →
      (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) → RetainedBaseFieldBounds (S := S) hG W U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
    ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ z, B μ z ∈ G.lie) →
      (∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) → (∀ c ∈ cO S n, σ.Qt B c = 0) →
      γ₁ * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B).re := by
  -- the constants, in the order of choices
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨m₁, R₁, ρS, cS, δ, B₁, -, hm₁2, hcS, hδ, hB₁, hside⟩ := unit_side_on_support hG hGc hconn R₀ 0
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨c₀c, Kc, hc₀c, hKc, hcircS⟩ := hcirc_step hG h hGc hN hh1
  obtain ⟨c₀p, hc₀p, hpairsS⟩ := hpairs_step hG hGc h hh1
  -- the numbers of the conclusion
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set c₁ : ℝ := (R₀.toContSeq).c1 1 δ with hc₁
  set cW : ℝ := Lr' * (R₀.toContSeq).c1 1 (δ / 4) with hcW
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; unfold Summation.ContSeq.c1; positivity
  have hcW0 : 0 ≤ cW := by rw [hcW]; unfold Summation.ContSeq.c1; positivity
  set k₁ : ℝ := (N : ℝ) ^ 2 * (144 * (252 * ((N : ℝ) * Real.sqrt N) * Real.sqrt N * Lr' ^ 2)) with hk₁
  set k₂ : ℝ := (N : ℝ) ^ 2 * (B₁ * Lr' ^ 3 * Real.exp (δ * (5 * Lr')) * c₁) with hk₂
  set K₃ : ℝ := k₁ + k₂ with hK₃
  set K₄ : ℝ := 1024 * N * Cerr h / 30 * (Real.pi / 2 * (Real.sqrt N * (6 * h + 5) * 2)) with hK₄
  set K₆ : ℝ := 64 * N * B₁ * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2) * Lr' ^ 3 with hK₆
  set γ' : ℝ := 1 / (30 * (2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16)) with hγ'
  have hγ'0 : 0 < γ' := by rw [hγ']; positivity
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; have := Cerr_nonneg h; positivity
  have hK₆0 : 0 ≤ K₆ := by
    rw [hK₆]; have := r0_pos (h := h) hrM; unfold Lr; positivity
  set Kall : ℝ := (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ + Kc) with hKall
  have hKall0 : 0 ≤ Kall := by rw [hKall]; positivity
  set Ksum : ℝ := K₄ / 16 + Kall / 2 + K₆ with hKsum
  have hKsum0 : 0 ≤ Ksum := by rw [hKsum]; positivity
  -- the smallness threshold
  set a₉ : ℝ := min (min cS (min (1 / (2 * Real.sqrt N + 1)) (min εP (εR / Lr' ^ 2))))
      (min (min c₀c c₀p) (min (1 / (2 * Kall + 1)) (min ((γ' / 32) / (Ksum + 1)) 1))) with ha₉
  have ha₉0 : 0 < a₉ := by
    rw [ha₉]
    exact lt_min (lt_min hcS (lt_min (by positivity) (lt_min hεP (div_pos hεR (by positivity)))))
      (lt_min (lt_min hc₀c hc₀p) (lt_min (by positivity) (lt_min (div_pos (by positivity) (by positivity)) one_pos)))
  refine ⟨R₀.L ^ (m₁ + 3), m₁, R₁, max ρS (max (24 * Lr') (max ((R₀.toContSeq).r1 1 δ)
      (max ((R₀.toContSeq).r1 1 (δ / 4)) (4 * Real.log R₀.L / δ)))), γ' / 32, a₉, by positivity, ha₉0, ?_⟩
  intro S n hSL hn hMM hϱ hΩ2 ΩD hW hcells hΩD W hNb U α₀ hα₀ hUG hUW hUB hMα r hr hLog σ hσ B hB hB0 hQ
  -- the step: block exponents, separations, sizes
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M3 : m₁ + 3 ≤ S.mM := S.le_mM_of_pow_le hMM'
  have hm₁M : m₁ ≤ S.mM := by omega
  have hmMT : S.mM ≤ S.mT := S.mM_le
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hRM24 : 24 * S.L ≤ S.R * S.L ^ S.mM := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
    rw [← hLS] at h1
    exact_mod_cast h1
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5n : 5 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM5n
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have hnl : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
    intro l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hn8 : 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n := by
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - n)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  have hUold := WalkFamilies.baseFieldBounds_oldSeq hG S n hUB
  -- numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a₉ := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hmin : ∀ {x y z : ℝ}, x ≤ min y z → x ≤ y ∧ x ≤ z := fun h' => ⟨h'.trans (min_le_left _ _),
    h'.trans (min_le_right _ _)⟩
  obtain ⟨hA1, hA2⟩ := hmin (le_refl a₉)
  obtain ⟨hA11, hA12⟩ := hmin hA1
  obtain ⟨hA121, hA122⟩ := hmin hA12
  obtain ⟨hA1221, hA1222⟩ := hmin hA122
  obtain ⟨hA21, hA22⟩ := hmin hA2
  obtain ⟨hA211, hA212⟩ := hmin hA21
  obtain ⟨hA221, hA222⟩ := hmin hA22
  obtain ⟨hA2221, hA2222⟩ := hmin hA222
  set γJ : ℝ := (S.L : ℝ) ^ 3 * α₀ with hγJ
  have hγJ0 : 0 ≤ γJ := by positivity
  have hsN : Real.sqrt N * α₀ ≤ 1 / 2 := by
    have h1 := hα₀a.trans hA121
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1, hα₀]
  have hαP : α₀ ≤ εP := hα₀a.trans hA1221
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans hA1222)
    rw [hLS]; linarith
  have hαc : α₀ ≤ c₀c := hα₀a.trans hA211
  have hαp : α₀ ≤ c₀p := hα₀a.trans hA212
  have hα1 : α₀ ≤ 1 := hα₀a.trans hA2222
  -- the neighbourhood of the Dirichlet domain and of `Ω_{n+1}`
  have hΩ0 : ∀ v, v ∈ (oldSeq S n).Ω 0 := fun v => by rw [(oldSeq S n).Ω_zero]; exact Set.mem_univ _
  have ha0 := a0_pos S
  have hsp0 : sp S.L S.k 0 = a0 S := by simp only [sp, pow_zero, one_mul]
  have hNear : RegularNear hG S n W U α₀ := regularNear_of_neighbourhood hG hn (by omega) hΩD hNb hUG hUB
  have hE : ∀ x ∈ (oldSeq S n).ef ⁻¹' ΩD, ∀ z, dist ((oldSeq S n).ef z) ((oldSeq S n).ef x) ≤ 2 * a0 (oldSeq S n) → z ∈ W :=
    fun x hx z hz => RetainedVariational.retained_plaquette_neighbourhood_ball (oldSeq S n) m₁ R₁ ΩD W hNb (Nat.zero_le _) (hΩ0 _) hx
      (hz.trans (by show 2 * a0 S ≤ 20 * sp S.L S.k 0; rw [hsp0]; linarith only [ha0]))
  -- the cells of the Dirichlet domain
  have hgrid : ∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lattices.Lat (ellT S.L S.mT) (WalkLocal.sM (oldSeq S n) 0) ∧
      ΩD = ⋃ x ∈ C, Lattices.cell (WalkLocal.sM (oldSeq S n) 0) x := by
    rcases hcells with h | h
    · refine ⟨_, subset_rfl, h.trans (Set.eq_univ_of_forall fun x => ?_).symm⟩
      obtain ⟨y, hy, hxy⟩ := Lattices.cells_cover (p := ellT S.L S.mT)
        (mul_pos (Nat.cast_pos.2 (pow_pos S.Lpos S.mM)) (Lattices.sp_pos (k := S.k) S.Lpos 0)) x
      exact Set.mem_iUnion₂.2 ⟨y, hy, hxy⟩
    · exact h
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h2 : (10 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 10 ≤ S.L ^ S.mT)
    unfold ellT
    linarith only [h2]
  -- the operators at the background
  have hop := hside (oldSeq S n) hSL hm₁M ((le_max_left _ _).trans hϱ) h16 h10' ΩD hW hgrid W hNb U α₀ hα₀.le
    (hα₀a.trans hA11) hUG hUW hUold
  -- the minimiser `A = H₁μ`, `μ = embB B`
  set A := dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B) with hAdef
  have hAlie : ∀ i x, A i x ∈ G.lie := (hop.real (embB S n B) (embB_mem_lie S n hB)).2
  have hQH : ∀ c, (Qseq (oldSeq S n) (fun _ => True) logM U A c)ᴴ = Qseq (oldSeq S n) (fun _ => True) logM U A c :=
    fun c => (hop.averageReal A hAlie c).1
  have hRH : ∀ x, (SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
      (Ds1L (aC (oldSeq S n)) U A) x)ᴴ = SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
        ((oldSeq S n).ef ⁻¹' ΩD) (Ds1L (aC (oldSeq S n)) U A) x := by
    intro x
    have hz := RsD_H1_zero hG (oldSeq S n) ΩD U (current (aC (oldSeq S n)) hG U) hop.clauses rfl (embB S n B)
    have hx : SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
        (Ds1L (aC (oldSeq S n)) U A) x = 0 := by
      rw [hAdef]; exact congrFun hz x
    rw [hx]; simp
  have hQA := hop.average (embB S n B) (fun c => GaugeGroup.lie_subset_lieC (embB_mem_lie S n hB c))
    (fun c hc => embB_supp S hn ΩD hΩD B c hc)
  -- the summation bounds
  have hRMr : ∀ {t : ℝ}, (R₀.toContSeq).r1 1 t ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ((oldSeq S n).toContSeq).r1 1 t ≤ (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) :=
    fun ht => by rw [CoreLean.SFBounds.r1_congr (S := oldSeq S n) hSL]; exact ht
  have hsumB : ∀ y : Bp (oldSeq S n), ∑ z : Bp (oldSeq S n), Real.exp (-(δ * dB (oldSeq S n) y z)) ≤ c₁ := by
    intro y
    have := sum_dB_le (oldSeq S n) hδ (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hϱ)))) y
    rwa [CoreLean.SFBounds.c1_congr (S := oldSeq S n) hSL] at this
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 < S.R * S.L ^ S.mM := by omega
    exact_mod_cast this
  have hlogRM : Real.log (oldSeq S n).L / (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) ≤ δ / 4 := by
    have h4 : 4 * Real.log R₀.L / δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))
    show Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 4
    have hlog : Real.log (S.L : ℝ) = Real.log (R₀.L : ℝ) := by rw [hSL]
    rw [div_le_iff₀ hRMpos, hlog]
    rw [div_le_iff₀ hδ] at h4
    linarith only [h4]
  have hsumW : ∀ q : Bp (oldSeq S n), ∑ y : Bp (oldSeq S n),
      Real.exp (-(δ / 2 * dB (oldSeq S n) y q)) * aB (oldSeq S n) y ≤ cW * aB (oldSeq S n) q := by
    intro q
    have := sum_dB_weighted_le (oldSeq S n) hδ hlogRM (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))) q
    rw [CoreLean.SFBounds.c1_congr (S := oldSeq S n) hSL] at this
    have e : ((oldSeq S n).L : ℝ) = Lr' := hLS
    rw [e] at this
    exact this
  -- `hΔ`: the terms `Δ'` and `Δ^{(2)}` in `ℓ²`
  have hA0 : ∀ i x, x ∉ (oldSeq S n).ef ⁻¹' ΩD → A i x = 0 := fun i x hx => by
    have e : piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) A = A := P_cinv (piF1_idem hG ((oldSeq S n).ef ⁻¹' ΩD)) _
    rw [← e]
    show (bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i).indicator (fun x => CoreLean.piProj hG (A i x)) x = 0
    exact Set.indicator_of_notMem (fun h : x ∈ bondsOf ((oldSeq S n).ef ⁻¹' ΩD) i => hx h.1) _
  have h1 := hessP_l2_le hG (oldSeq S n) U (ε := ((oldSeq S n).L : ℝ) ^ 2 * α₀) (by positivity) ((oldSeq S n).ef ⁻¹' ΩD)
    (hPl_of_regular hG (oldSeq S n) U hUold hE hα₀.le hRM4 hsN) (hAd_of_G (oldSeq S n) hUG) A
    (fun i x => GaugeGroup.lie_subset_lieC (hAlie i x)) hA0
  have h2 := vertex_l2_le (oldSeq S n) (dirichletDelta2 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U))
    hop.secondSymm hB₁ hγJ0 hop.vertex hδ.le hsumB A
  have hLo : ((oldSeq S n).L : ℝ) = Lr' := hLS
  rw [hLo] at h1 h2
  have hΔ := hΔ_of_bounds (k₁ := k₁) (k₂ := k₂) (ε := α₀) (a := wnorm (oldSeq S n) A)
    (le_of_le_of_eq h1 (by rw [hk₁]; ring)) (le_of_le_of_eq h2 (by rw [hk₂, hγJ, hLS]; ring))
  -- `hcirc`
  have hcirc := hcircS S hhS hn hnl hRM4 ΩD hΩD U hα₀.le hNear hαc hop.good B A hB0 hQA hAlie
  -- `hpairs`
  have hQ' : ∀ c ∈ cO S n, Qt (RetainedGauge.averaged S U n) (up (hS S) S.mT S.k n c.2) c.1 (hS S) B = 0 := by
    intro c hc
    have := hQ c hc
    simp only [CoordSetting.Qt, hσ] at this
    exact this
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  obtain ⟨hGs, hpairs⟩ := hpairsS S hhS hRegP' hRegR' hNear hα₀.le hαP hαR hRM4 hRM5 hn hn8 hΩ2 hαp B hB hB0 hQ'
  have hγK : γ' - K₄ * α₀ = 1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) / 30 *
      (Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀))) := by rw [hγ', hK₄, hhS]; ring
  rw [← hγK] at hpairs
  have hVq : RetainedGauge.averaged S U n = Vq (hS S) S.mT S.k U n := rfl
  have hpairs' : (γ' - K₄ * α₀) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      8 * (Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 + (G2 S n σ.Vref B).re) := by
    rw [hσ, ← hVq]; exact hpairs
  rw [← hσ] at hGs
  -- `hcur`
  have hcur := hcur_step hG S n hn ΩD U σ hh1S hmT1 hGc hr hLog hrM B hB hB0 hB₁ hγJ0 hcW0
    (fun p Z _ y x hx i => hop.column p Z y x hx i)
    (fun i x hx => support_current_norm hG (oldSeq S n) hNb hUold hRM4 hx) hsumW
  have hK₆e : 64 * N * B₁ * cW * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) * γJ = K₆ * α₀ := by
    rw [hK₆, hγJ, hhS, hLS]; ring
  rw [hK₆e] at hcur
  -- the smallness conditions of the conclusion
  have hsq : α₀ ^ 2 ≤ α₀ := by nlinarith only [hα₀, hα1]
  have e1 : (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) ≤ Kall * α₀ := by
    rw [hKall]
    have hq : Kc * α₀ ^ 2 ≤ Kc * α₀ := mul_le_mul_of_nonneg_left hsq hKc
    have hN0 : 0 ≤ (N : ℝ) ^ 2 * (B₁ * c₁) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hq hN0]
  have hs0 : (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) ≤ 1 / 2 := by
    have e2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kall + 1)).1 (hα₀a.trans hA221)
    linarith only [e1, e2, hα₀]
  have hs : K₄ * α₀ / 16 + (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) / 2 + K₆ * α₀ ≤
      γ' / 32 := by
    have e2 := (le_div_iff₀ (by positivity : (0 : ℝ) < Ksum + 1)).1 (hα₀a.trans hA2221)
    have e3 : K₄ * α₀ / 16 + (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) / 2 + K₆ * α₀ ≤
        Ksum * α₀ := by rw [hKsum]; linarith only [e1]
    linarith only [e3, e2, hα₀]
  -- the assembly
  exact unit_lattice_i_core hG S hn ΩD hΩD U σ B hB hop.inv hop.clauses hop.fine hop.layer hQA hQH hRH hAlie hop.top hop.symm
    hop.pos (by positivity) (hop.cell c₁ hsumB) hα₀.le hKc hK₃0 hK₄0 hK₆0 hΔ hcirc hGs hpairs' hcur hs0 hs

open Classical in
/-- **`thm:unit-lattice`(i) at a background which is regular on a wide Dirichlet domain `Ω_D`**: the case `W = 𝕋` of `unit_lattice_i_bg_support`. -/
theorem unit_lattice_i_bg (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₁ a₉ : ℝ), 0 < γ₁ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
    ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ z, B μ z ∈ G.lie) →
      (∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) → (∀ c ∈ cO S n, σ.Qt B c = 0) →
      γ₁ * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B).re := by
  obtain ⟨M₁, m₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, h⟩ := unit_lattice_i_bg_support hG hGc hconn hN R₀ hrM
  refine ⟨M₁, 0, ϱ, γ₁, a₉, hγ₁, ha₉, ?_⟩
  intro S n hSL hn hMM _ hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα
  exact h S n hSL hn hMM hϱ hΩ2 ΩD hW hcells hΩD Set.univ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _) U α₀ hα₀ hU.1
    (fun _ _ h' => absurd ⟨Set.mem_univ _, Set.mem_univ _⟩ h')
    (RetainedSmallField.regularField_baseBounds S U hα₀.le hU) hMα

open Classical in
/-- **`thm:unit-lattice`(i), Positivity, at a background on a support**: there are `M₁, ϱ` (the setting's constants), `m₁, R₁`
(the size of the neighbourhood of `Ω_D` in the support), and `γ₀ > 0`, `a₉ > 0`,
depending on `L`, `G` and `r_M` only, such that in the setting of a step (`M ≥ M₁`, `RM ≥ ϱ`,
`Ω_{n+2} = ∅`, a wide Dirichlet domain of cells containing the `3a_{n+1}`-neighbourhood of
`Ω_{n+1}`), for data as in `unit_lattice_i_bg_support` with a constant `α₀ > 0`, `Mα₀ ≤ a₉` and the coordinate setting `σ` of the step
(`𝖼' = 𝖼(𝒪)`, `𝖻' = 𝖻(𝒪)`, real, `V^{(n)} = M^n(U)`), `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥ γ₀Σ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²` for the
functions `B̃` with values in `𝔤`. -/
theorem unit_lattice_i_final_support (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ m₁ R₁ : ℕ) (ϱ γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ W : Set (Site (SequenceAverages.N0 S)), RetainedBaseNeighbourhood (oldSeq S n) m₁ R₁ ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → LatticeKappa.IsGField G U →
      (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) → RetainedBaseFieldBounds (S := S) hG W U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∀ (Bt : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, Bt μ x ∈ G.lie) →
      γ₀ * ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap Bt)).re := by
  obtain ⟨M₁, m₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, hbg⟩ := unit_lattice_i_bg_support hG hGc hconn hN R₀ hrM
  refine ⟨M₁, m₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, ?_⟩
  intro S n hSL hn hMM hϱ hΩ2 ΩD hW hcells hΩD W hNb U α₀ hα₀ hUG hUW hUB hMα r hr hLog hrMG σ hσ hcs hbs hreal Bt hBt
  have hh : 1 ≤ hS S := by have := S.three_le_L; have := SequenceAverages.L_eq S; omega
  have hm : 1 ≤ S.mT := S.one_le_mT
  set CB := σ.Cmap Bt with hCB
  have hCg : ∀ μ x, CB μ x ∈ G.lie := Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG hBt
  have hC0 : ∀ ν z, (ν, z) ∉ bO S n → CB ν z = 0 := fun ν z hz =>
    Cmap_zero_off σ Bt (fun h' => hz ((hbs _).1 h'))
  have hCQ : ∀ c ∈ cO S n, σ.Qt CB c = 0 := fun c hc => by
    have := LQt_Cmap σ hh hm hn hrM Bt ((hcs c).2 hc)
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.2 (by omega))
    · exact h0
  have hmain := hbg S n hSL hn hMM hϱ hΩ2 ΩD hW hcells hΩD W hNb U α₀ hα₀ hUG hUW hUB hMα hr hLog σ hσ CB hCg hC0 hCQ
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left ?_ hγ₁.le
  calc ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2)
      = ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (CB b.1 b.2) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have := congrFun (congrFun (restrictStar_Cmap σ Bt) b.1) b.2
        simp only [CoordSetting.restrictStar, if_pos hb] at this
        rw [← hCB] at this; rw [this]
    _ ≤ ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (CB b.1 b.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact (hbs b).1 hb.1) fun _ _ _ => hs2_nonneg _

open Classical in
/-- **`thm:unit-lattice`(i), Positivity**, at a background which is regular on a wide Dirichlet domain `Ω_D`: there are `M₁, R₁, ϱ` (the setting's constants) and `γ₀ > 0`, `a₉ > 0`,
depending on `L`, `G` and `r_M` only, such that in the setting of a step (`M ≥ M₁`, `RM ≥ 6LR₁M₁`, `RM ≥ ϱ`,
`Ω_{n+2} = ∅`, a wide Dirichlet domain of cells containing the `3a_{n+1}`-neighbourhood of
`Ω_{n+1}`), for data regular with a constant `α₀ > 0` with `Mα₀ ≤ a₉` and the coordinate setting `σ` of the step
(`𝖼' = 𝖼(𝒪)`, `𝖻' = 𝖻(𝒪)`, real, `V^{(n)} = M^n(U)`), `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥ γ₀Σ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²` for the
functions `B̃` with values in `𝔤`. -/
theorem unit_lattice_i_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∀ (Bt : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, Bt μ x ∈ G.lie) →
      γ₀ * ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap Bt)).re := by
  obtain ⟨M₁, m₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, h⟩ := unit_lattice_i_final_support hG hGc hconn hN R₀ hrM
  refine ⟨M₁, 0, ϱ, γ₁, a₉, hγ₁, ha₉, ?_⟩
  intro S n hSL hn hMM _ hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα
  exact h S n hSL hn hMM hϱ hΩ2 ΩD hW hcells hΩD Set.univ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _) U α₀ hα₀ hU.1
    (fun _ _ h' => absurd ⟨Set.mem_univ _, Set.mem_univ _⟩ h')
    (RetainedSmallField.regularField_baseBounds S U hα₀.le hU) hMα

end RetainedUnit
end CoreLean
