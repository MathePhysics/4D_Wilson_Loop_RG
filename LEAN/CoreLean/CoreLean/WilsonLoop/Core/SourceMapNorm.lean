module

public import CoreLean.WilsonLoop.Core.SourceMapBounds
public import CoreLean.WilsonLoop.Core.StraightLiftLocality
import CoreLean.RetainedTripleSetMoments
import CoreLean.RetainedUnitCircBox
import CoreLean.UnitLatticeIIIProof
import CoreLean.WilsonLoop.Core.AverageOrderMoved
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.TripleSetNorm

/-!
# The map of the sources of two runs in the norm of the sources

The map `Π(K, ψ, p) = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of Supplement `eq:divergence-source-map` is bounded
in the norms `‖·‖_{β,1}` of the sources, in the torus setting.  `Core/SourceMapBounds.lean` has the
first two entries.  This file adds the transposed lift `𝓛ᵀ` and the sum of the three.

## Main statements

* `MultiscaleAverages.exists_norm_straightLiftT_le_of_plaqBoundHS`: the bound of the transposed
  lift at a gauge field with small plaquettes near the bond.
* `MultiscaleAverages.exists_norm_firstFormLiftT_le`: the same for `𝓛ᵀ` of two runs.
* `SeqDom.IsLocalShift.exists_value_sourceMap_le`: the bound of `𝓛ᵀp` in the supremum norm.
* `SeqDom.IsLocalShift.exists_sourceNorm_sourceMap_le`: the bound of `Π𝔰`.

## Implementation notes

The statements are for configurations with unitary values.  The gauge group enters neither the map
`Π` nor the norms, so the bounds for a closed gauge group are used for `U(N)`.

## References

* Supplement `eq:divergence-source-map`, `lem:form-lift`(i), (ii), (iv),
  `prop:two-run-parameter-fields`.
* Core `lem:axial-box`, `eq:divergence-source-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths RelativeAverage RegularAverages BlockHolonomies Blocks RetainedUnit

/-! ### The transposed lift at small plaquettes -/

namespace MultiscaleAverages

/-- **The diagonal blocks of the lift at small plaquettes** (Supplement `lem:form-lift`(i)): the
hypothesis on the cube gauge of `exists_norm_faceN_sub_le_of_gauge` holds for the axial gauge of the
box of the bond (Core `lem:axial-box`). -/
theorem exists_norm_faceN_sub_le_of_plaqBoundHS (N h : ℕ) :
    ∃ c > 0, ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1))), V.IsGaugeField →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ μ)) c →
      ‖((2 * h + 1 : ℕ) : ℂ) • faceN V μ y hj - 1‖ ≤ 1 / 8 := by
  obtain ⟨c₁, C, hc₁, hC, H⟩ := exists_norm_faceN_sub_le_of_gauge N h
  obtain ⟨r, hr, hax⟩ := plaq_axial_gauge (N := N) unitaryGauge
    unitaryGauge_isClosed
  have hL := Lr_pos h
  -- the size of the axial gauge is `π/2 * (S * c)`
  set S : ℝ := Real.sqrt N * (8 * h + 2) with hS
  have hS₀ : 0 ≤ S := by positivity
  set D : ℝ := S / r + 2 ^ 10 * Lr h * (Real.pi / 2 * S) + 2 ^ 6 * Lr h * C + 1 with hD
  have h₁ : 0 ≤ S / r := by positivity
  have h₂ : 0 ≤ 2 ^ 10 * Lr h * (Real.pi / 2 * S) := by positivity
  have h₃ : 0 ≤ 2 ^ 6 * Lr h * C := by positivity
  have hD₀ : 0 < D := by positivity
  have hsmall {K : ℝ} (hK : K ≤ D) : K * min c₁ D⁻¹ ≤ 1 :=
    (mul_le_mul hK (min_le_right _ _) (by positivity) hD₀.le).trans_eq (mul_inv_cancel₀ hD₀.ne')
  refine ⟨min c₁ D⁻¹, by positivity, fun {m k j} hj hn V μ y hV hP ↦ ?_⟩
  have hc₀ : 0 ≤ min c₁ D⁻¹ := by positivity
  obtain ⟨A, hA, hu, -⟩ := hax V hV (up h m k j y) h μ μ _ hn hc₀ hP (by
    have := hsmall (K := S / r) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one hr] at this)
  have hgauge (ν z) (hz : BoxBond (up h m k j y) h μ ν z) :=
    hA ν z (inBox_of_bmp hz.1) (inBox_of_bmp hz.2)
  refine H hj hn V μ y _ (α := Real.pi / 2 * (S * min c₁ D⁻¹)) hu
    (fun ν z _ ↦ unitaryGauge.carrier.mul_mem
      (unitaryGauge.carrier.mul_mem (hu z) (hV ν z))
      (unitaryGauge.carrier.inv_mem (hu _)))
    (by positivity) hc₀ (min_le_left _ _) ?_ (hsmall (by linarith))
    (fun ν z hz ↦ ⟨A ν z, (hgauge ν z hz).2.2, (hgauge ν z hz).2.1⟩) fun ρ ν z hz ↦ ?_
  · have := hsmall (K := 2 ^ 10 * Lr h * (Real.pi / 2 * S)) (by linarith)
    linarith
  · rw [plaq_gauge]
    have hi := (unitaryGauge (N := N)).carrier.inv_mem (hu z)
    have := hs_conj_sub_one (V := plaq V ρ ν z) hi
    rw [inv_inv] at this
    exact this.trans_le (hP ρ ν z hz)

/-- **The bound of the transposed lift at small plaquettes** (Supplement `lem:form-lift`(ii), (iv)):
`|𝓛ᵀg| ≤ C sup |g|`, the supremum over the bonds within three coarse steps of the first end, for a
gauge field whose plaquettes are at most `c` there. -/
theorem exists_norm_straightLiftT_le_of_plaqBoundHS (N h : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (D : Site (nn h m k (j + 1)) → Prop)
        (g : Form1 N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1))) {M : ℝ},
      V.IsGaugeField →
      PlaqBoundHS V {s | dinf s (up h m k j y) ≤ 3 * (2 * h + 1)} c →
      (∀ ν s, dinf s (up h m k j y) ≤ 3 * (2 * h + 1) → ‖g ν s‖ ≤ M) →
      ‖straightLiftT V hj D g μ y‖ ≤ C * M := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_norm_faceN_sub_le_of_plaqBoundHS N h
  obtain ⟨c₂, C, hc₂, hC, H₂⟩ := exists_norm_straightLiftT_le N h
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, hC, fun {m k j} hj hn V D g μ y M hV hP hg ↦ ?_⟩
  refine H₂ hj hn V D g μ y hV (fun ν w _ hw ↦ ?_) hg
  -- the box of a bond one coarse step away
  have hbox : boxR (up h m k j w) (loD h) (hiD h ν ν) ⊆
      {s | dinf s (up h m k j y) ≤ 3 * (2 * h + 1)} := by
    rintro _ ⟨v, hv, rfl⟩
    have h₁ : dinf (ofs (up h m k j w) v) (up h m k j w) ≤ 3 * h + 1 :=
      GridMaps.dinf_ofs_self_le _ fun κ ↦ by
        have := hv κ
        simp only [loD, hiD] at this
        rw [abs_le]
        push_cast
        split_ifs at this <;> omega
    have h₂ : dinf (up h m k j w) (up h m k j y) ≤ (2 * h + 1) * 1 :=
      (dinf_up_le hj w y).trans (Nat.mul_le_mul_left _ (dinf_comm y w ▸ hw))
    exact (dinf_triangle _ (up h m k j w) _).trans (by omega)
  have hP' := hP.mono hbox le_rfl
  exact ⟨H₁ hj hn V ν w hV fun ρ σ z hz ↦ (hP' ρ σ z hz).trans (min_le_left _ _),
    fun ρ σ z hz ↦ (hP' ρ σ z hz).trans (min_le_right _ _)⟩

/-- **The bound of `𝓛ᵀ` between the finest lattices of the two runs** (Supplement
`lem:form-lift`(iv)), at the bond of run A with the first end `y`. -/
theorem exists_norm_firstFormLiftT_le (N h : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {m k : ℕ}, 4 * h + 4 ≤ nn h m (k + 1) 0 →
      ∀ (U : Config N (nn h m (k + 1) 0)) (p : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4)
        (y : Site (nn h m (k + 1) 1)) {M : ℝ}, U.IsGaugeField →
      PlaqBoundHS U {s | dinf s (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)} c →
      (∀ ν s, dinf s (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1) → ‖p ν s‖ ≤ M) →
      ‖firstFormLiftT U p μ (y.cast (nn_succ_succ h m k 0))‖ ≤ C * M := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_straightLiftT_le_of_plaqBoundHS N h
  refine ⟨c, hc, C, hC, fun {m k} hn U p μ y M hU hP hp ↦ ?_⟩
  rw [firstFormLiftT_apply_cast]
  exact H (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hn U ⊤ p μ y hU hP hp

end MultiscaleAverages

/-! ### The map of the sources -/

namespace Lattices.SeqDom.IsLocalShift

open SequenceAverages MultiscaleAverages WalkLocal WilsonLoop

/-- **The transposed lift in the supremum norms of two runs** (Supplement
`eq:divergence-source-map`, `lem:form-lift`(iv)), in the torus setting: all sites of run A have the
scale `n` and `Ω^B_1 = 𝕋`.  Let `Y_B` contain the points within `5a_n` of `Y_A`, and let the
plaquettes of `U` in `Y_B` be at most `α (a_{-1}/a_n)²`, `α ≤ c`.  Then
`‖𝓛ᵀp‖_{Y_A} ≤ C ‖p‖_{Y_B}`, with the weight `a_n^{-σ}` in both norms.  The numbers `c` and `C`
depend on `N` and `L` only. -/
theorem exists_value_sourceMap_le (N : ℕ) [NeZero N] (L : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L → sh.E = Set.univ →
      ∀ n, A.Ω n = Set.univ → A.Ω (n + 1) = ∅ →
      ∀ (U : Config N (SequenceAverages.N0 sh.fine)), U.IsGaugeField →
      ∀ (YA YB : Set (Tor (ellT A.L A.mT))),
        (∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB) →
      ∀ α, 0 ≤ α → α ≤ c → PlaqBoundHS U (sh.fine.ef ⁻¹' YB)
          (α * (a0 sh.fine / sp A.L A.k n) ^ 2) →
      ∀ (σ : ℝ) (𝔰 : Form2 N (SequenceAverages.N0 sh.fine) ×
          Form0 N (SequenceAverages.N0 sh.fine) × Form1 N (SequenceAverages.N0 sh.fine)),
        retainedTripleSetValue (S := A) YA (fun _ ↦ 1) σ (sh.sourceMap U 𝔰).2.2 ≤
          C * retainedTripleSetValue (S := sh.fine) YB (fun _ ↦ 1) σ 𝔰.2.2 := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_firstFormLiftT_le N ((L - 1) / 2)
  refine ⟨c, hc, C, hC, ?_⟩
  rintro A sh rfl hE n hΩ hΩ' U hU YA YB hY α hα hαc hP σ 𝔰
  rw [sh.curvature_eq] at hP
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  have hAL : A.L = 2 * hS A + 1 := L_eq A
  have hpow : A.L ≤ A.L ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero _
  have hn : 4 * hS A + 4 ≤ nn (hS A) A.mT (A.k + 1) 0 :=
    four_mul_add_four_le_nn (by have := A.three_le_L; omega) (by have := A.one_le_mT; omega)
      (Nat.succ_pos _)
  -- the spacings of the two runs agree
  have hunit (x : Site (SequenceAverages.N0 A)) (z : Site (SequenceAverages.N0 sh.fine)) :
      vectorBlockSpacing A x = vectorBlockSpacing sh.fine z := by
    rw [vectorBlockSpacing, vectorBlockSpacing, sc_eq_of_single_layer hΩ hΩ',
      sh.sc_fine_eq hE hΩ hΩ', sh.a0_eq_mul_a0_fine, pow_succ]
    change _ = a0 sh.fine * ((A.L : ℝ) ^ n * A.L)
    ring
  set V := retainedTripleSetValue (S := sh.fine) YB (fun _ ↦ 1) σ 𝔰.2.2 with hV
  have hV₀ : 0 ≤ V := retainedTripleSetValue_nonneg fun _ ↦ zero_le_one
  refine Real.sSup_le ?_ (mul_nonneg hC hV₀)
  rintro _ ⟨μ, x, hx, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS A) A.mT (A.k + 1) 1),
      y.cast (nn_succ_succ (hS A) A.mT A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS A) A.mT A.k 0)).surjective x
  set x := y.cast (nn_succ_succ (hS A) A.mT A.k 0)
  set P := vectorBlockSpacing A x ^ (-σ) with hPdef
  have hP₀ : 0 < P := Real.rpow_pos_of_pos (vectorBlockSpacing_pos _ _) _
  have hmem {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * (2 * hS A + 1)) : sh.fine.ef z ∈ YB :=
    sh.ef_mem_of_dinf_up_le hY hx (by rw [← hAL] at hz; omega)
  have hval (ν) (z : Site (SequenceAverages.N0 sh.fine))
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * (2 * hS A + 1)) :
      ‖𝔰.2.2 ν z‖ ≤ V / P := by
    rw [le_div_iff₀' hP₀]
    have h := retainedTripleSet_value_site (S := sh.fine) YB (fun _ ↦ 1) σ 𝔰.2.2 ν z (hmem hz)
    rwa [landauSiteWeight, one_mul, ← hunit x z] at h
  have hc' : α / ((A.L : ℝ) ^ (n + 1)) ^ 2 ≤ c :=
    (div_le_self hα (one_le_pow₀ (one_le_pow₀ hL))).trans hαc
  have key := H (m := A.mT) (k := A.k) hn U 𝔰.2.2 μ y hU (hP.mono (fun z hz ↦ hmem hz) hc') hval
  calc _ = P * ‖(sh.sourceMap U 𝔰).2.2 μ x‖ := by rw [landauSiteWeight, one_mul]
    _ ≤ P * (C * (V / P)) := mul_le_mul_of_nonneg_left key hP₀.le
    _ = C * V := by field_simp

/-- **The map `Π` of the sources is bounded in the norm of the sources** (Supplement
`eq:divergence-source-map`), in the torus setting: for `Y_A`, `Y_B` and `U` as in
`exists_value_sourceMap_le` and `β ≤ β₀ ≤ 1`, `‖Π𝔰‖_{β,Y_A} ≤ C ‖𝔰‖_{β₀,Y_B}`, with the transports
of `Ũ = M(U)` on the left and those of `U` on the right. -/
theorem exists_sourceNorm_sourceMap_le (N : ℕ) [NeZero N] (L : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L → sh.E = Set.univ →
      ∀ n ≤ A.k, A.Ω n = Set.univ → A.Ω (n + 1) = ∅ →
      ∀ (U : Config N (SequenceAverages.N0 sh.fine)), U.IsGaugeField →
      ∀ (YA YB : Set (Tor (ellT A.L A.mT))),
        (∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB) →
      ∀ α, 0 ≤ α → α ≤ c → PlaqBoundHS U (sh.fine.ef ⁻¹' YB)
          (α * (a0 sh.fine / sp A.L A.k n) ^ 2) →
      ∀ β β₀ : ℝ, β ≤ β₀ → β₀ ≤ 1 →
      ∀ 𝔰 : Form2 N (SequenceAverages.N0 sh.fine) × Form0 N (SequenceAverages.N0 sh.fine) ×
          Form1 N (SequenceAverages.N0 sh.fine),
        retainedTripleSetSourceNorm (S := A) YA (sh.averageMap U) (fun _ ↦ 1) β
            (sh.sourceMap U 𝔰) ≤
          C * retainedTripleSetSourceNorm (S := sh.fine) YB U (fun _ ↦ 1) β₀ 𝔰 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_holder_sourceMap_le (N := N) unitaryGauge
    unitaryGauge_isClosed L
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_value_sourceMap_le N L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro A sh hL hE n hn hΩ hΩ' U hU YA YB hY α hα hαc hP β β₀ hβ hβ₀ 𝔰
  obtain ⟨hK, hψ⟩ := H₁ sh hL hE n hn hΩ hΩ' U hU YA YB hY α hα (hαc.trans (min_le_left _ _)) hP
    β β₀ (-2) hβ hβ₀ 𝔰.1 𝔰.2.1 𝔰.2.2
  have hp := H₂ sh hL hE n hΩ hΩ' U hU YA YB hY α hα (hαc.trans (min_le_right _ _)) hP (-3) 𝔰
  have h₀ {C t : ℝ} (ht : 0 ≤ t) (hC : C ≤ max C₁ C₂) : C * t ≤ max C₁ C₂ * t :=
    mul_le_mul_of_nonneg_right hC ht
  unfold retainedTripleSetSourceNorm
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (hK.trans (h₀ ?_ (le_max_left _ _)))
    (hψ.trans (h₀ ?_ (le_max_left _ _)))) (hp.trans (h₀ ?_ (le_max_right _ _)))
  · exact retainedTripleSetHolder_nonneg fun _ ↦ zero_le_one
  · exact retainedTripleSetHolder_nonneg fun _ ↦ zero_le_one
  · exact retainedTripleSetValue_nonneg fun _ ↦ zero_le_one

end Lattices.SeqDom.IsLocalShift

end CoreLean
