module

public import CoreLean.NearDataGeom
public import CoreLean.LACubeStep2

@[expose] public section

/-! # The forms of the summands of `𝖪_□` of corresponding cubes

BALABAN_CORE.tex, `eq:cube-constituent` and the proof of `prop:localised-action`(ii): the number `𝖼^{Z_τ}_τ` of a term
is `boxInt` at the forms `𝔥`, `𝐀' = Ad_Θ𝓗` on `□^{∼4}` (`cubeAp`) and `δ𝐀 = Ad_Θ(ζ_□𝓗)` (`cubeFieldA`). For a good cube
`□` of the step with `□̂₀ ⊂ Y` and its image cube, at a bond `(x, x + a₀e_μ)` whose ends lie in `X̂`:
* `ζ_□` vanishes off `□₀` (`zeta_ne_cube0`: the corner of the cube lies within `2s` of a site where it does not
  vanish, `near_of_scaleZeta_ne`), and it is carried at a site whose box of the radius `11L^{m_M+n}` lies in `X̂`
  (`cubeStep_zeta`, `seqZeta_some_map`);
* the cells about the centres of `□₀` and `□'₀` correspond at the fine sites of `□₀` (`cell_cube0_map`), so the sites
  of `□^{∼4}` and `□'^{∼4}` correspond at the sites of `X̂` (`cube4_site_map`; off `□₀` neither holds: the image of a
  site of `X̂` off `□₀` is not a site of `□'₀`, `cube0_map` and the injectivity of `τ` on `X̂`), and so do their bonds
  (`cube4_bond_map`);
* `𝐀'` and `δ𝐀` are carried where `Θ` is carried on `□₀`, `𝓗` on `X̂`, and `ζ_□` at the site (`cubeAp_map`,
  `cubeFieldA_map`); with `cubeStep_h` and `cubeStep_theta` this is the correspondence of the three forms at the bonds
  of `X̂` (`cubeStep_forms`), the hypothesis `hhA` of `boxInt_map`.
* `zeta_ne_cube0`, `cubeStep_zeta`, `cell_cube0_map`, `cube4_site_map`, `cube4_bond_map`, `cubeAp_map`,
  `cubeFieldA_map`, `cubeStep_forms`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

/-- **`ζ_□` vanishes off `□₀`.** -/
lemma zeta_ne_cube0 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (hk : IsGood S n k)
    {x : Site (SequenceAverages.N0 S)}
    (hx : zetaSite (S := S) (n := n) (some ⟨Fin.last n, ⟨k, hk⟩⟩) x ≠ 0) : S.ef x ∈ cube0 S n k := by
  have h1 : scaleZeta S n k (S.ef x) ≠ 0 := left_ne_zero_of_mul hx
  have h2 := near_of_scaleZeta_ne S k h1
  have hs := stepSide_pos S n
  rw [cube0_eq_cell S hn k, cornerPt_eq_offset, mem_cell]
  refine (pi_norm_le_iff_of_nonneg (by linarith only [hs])).2 fun ν => ?_
  rw [Pi.sub_apply, ← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_coe_le (p := ellT S.L S.mT) (stepSide S n / 2)
  rw [abs_of_pos (by linarith only [hs])] at h3
  linarith only [h2 ν, h3, hs]

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- **`𝐀' = Ad_Θ𝓗` on `□^{∼4}` is carried** where the bonds of `□^{∼4}` correspond, `Θ` is carried at the bonds of
`□^{∼4}`, and `𝓗` is carried. -/
lemma cubeAp_map {n : ℕ} {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
    (Θ : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Θ' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
    {x : Site (SequenceAverages.N0 G.T)} (μ : Fin 4)
    (hb : G.τ.map x ∈ bondsOf (fineSet G.S' (cube4 G.S' n k')) μ ↔ x ∈ bondsOf (fineSet G.S (cube4 G.S n k)) μ)
    (hΘ : x ∈ bondsOf (fineSet G.S (cube4 G.S n k)) μ → Θ' (G.τ.map x) = Θ x) (hH : H' μ (G.τ.map x) = H μ x) :
    cubeAp G.S' n k' Θ' H' μ (G.τ.map x) = cubeAp G.S n k Θ H μ x := by
  unfold cubeAp
  split_ifs with h1 h2 h2
  · rw [hΘ h2, hH]
  · exact absurd (hb.1 h1) h2
  · exact absurd (hb.2 h2) h1
  · rfl

/-- **`δ𝐀 = Ad_Θ(ζ𝓗)` is carried** where `ζ` and `𝓗` are carried and `Θ` is carried where `ζ` does not vanish. -/
lemma cubeFieldA_map (Θ : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Θ' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ζ : Site (SequenceAverages.N0 G.S) → ℝ) (ζ' : Site (SequenceAverages.N0 G.S') → ℝ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
    {x : Site (SequenceAverages.N0 G.T)} (ν : Fin 4) (hζ : ζ' (G.τ.map x) = ζ x)
    (hΘ : ζ x ≠ 0 → Θ' (G.τ.map x) = Θ x) (hH : H' ν (G.τ.map x) = H ν x) :
    cubeFieldA G.S' Θ' ζ' H' ν (G.τ.map x) = cubeFieldA G.S Θ ζ H ν x := by
  unfold cubeFieldA zetaField
  rw [hζ, hH]
  by_cases hz : ζ x = 0
  · rw [hz]
    simp only [Complex.ofReal_zero, zero_smul, Ad, mul_zero, zero_mul]
  · rw [hΘ hz]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)

include hmM hvd hdN hdN' h10 h10' in
/-- **The cells about the centres of `□₀` and `□'₀` correspond at the fine sites of `□₀`.** -/
theorem cell_cube0_map (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) {A : ℝ} (hA : 0 ≤ A) {x : Site (SequenceAverages.N0 G.T)}
    (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    G.T'.ef (G.τ.map x) ∈ cell A (cornerPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) ↔
      G.T.ef x ∈ cell A (cornerPt G.S G.n k) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set z : Site (SequenceAverages.N0 G.T) := crd G.T 0 (kPt G.S G.n k) with hzdef
  set s := stepSide G.S G.n with hsdef
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hs : s = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hs' : stepSide G.S' G.n = s := stepSide_corr hmM G.n
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have h60' : 60 * P < SequenceAverages.N0 G.T' := sixtyP_lt' hmM h10'
  have hz : G.T.ef z = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hz' : G.T'.ef (G.τ.map z) = kPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) :=
    (kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX).symm
  have hp : cornerPt G.S G.n k = fun ν => G.T.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT)) := by
    rw [cornerPt_eq_offset, hz, ← hsdef]
    rfl
  have hp' : cornerPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) =
      fun ν => G.T'.ef (G.τ.map z) ν + ((s / 2 : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) := by
    rw [cornerPt_eq_offset, hz', hs']
    rfl
  have hℓ : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
    ellT_eq_N G.T.Lpos (N0_eq G.T)
  have hℓ' : ellT G.T'.L G.T'.mT = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T := by
    rw [← a0_eq_real (G := G)]; exact ellT_eq_N G.T'.Lpos (N0_eq G.T')
  have hsmR : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T.L G.T.mT := by
    have h : ((60 * P : ℕ) : ℝ) ≤ (SequenceAverages.N0 G.T : ℝ) := by exact_mod_cast h60.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ]; linarith only [this, hPa]
  have hsmR' : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T'.L G.T'.mT := by
    have h : ((60 * P : ℕ) : ℝ) ≤ (SequenceAverages.N0 G.T' : ℝ) := by exact_mod_cast h60'.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ']; linarith only [this, hPa]
  have hbound : ∀ d : ℤ, |d| ≤ 7 * (P : ℤ) →
      2 * |(d : ℝ) * SequenceAverages.a0 G.T - (fun _ : Fin 4 => s / 2) 0| ≤ 16 * ((P : ℝ) * SequenceAverages.a0 G.T) := by
    intro d hd
    have hdR : |(d : ℝ)| ≤ 7 * (P : ℝ) := by exact_mod_cast hd
    obtain ⟨hl, hu⟩ := abs_le.1 hdR
    have hu' := mul_le_mul_of_nonneg_right hu ha.le
    have hl' := mul_le_mul_of_nonneg_right hl ha.le
    have h : |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ 8 * ((P : ℝ) * SequenceAverages.a0 G.T) :=
      abs_le.2 ⟨by rw [hs]; linarith only [hl', hPa], by rw [hs]; linarith only [hu', hPa]⟩
    show 2 * |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ _
    linarith only [h]
  obtain ⟨hWX, -⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hxz := cube0_near k hx
  rw [hp, hp']
  exact mem_cell_offset_map hkX (hWX hx) (fun _ => s / 2) hA
    (fun ν => (hbound _ (hxz ν)).trans hsmR) (fun ν => (hbound _ (hxz ν)).trans hsmR')

include hmM hvd hdN hdN' h10 h10' in
/-- **The sites of `□^{∼4}` and `□'^{∼4}` correspond at the sites of `X̂`.** -/
theorem cube4_site_map (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.T'.ef (G.τ.map x) ∈ cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) ↔ G.T.ef x ∈ cube4 G.S G.n k := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hs := stepSide_pos G.S G.n
  have hs' := stepSide_pos G.S' G.n
  have e4 : ∀ (S : SeqDom) (hn : G.n ≤ S.k) (k : Fin 4 → Fin (stepQ S G.n)),
      cube4 S G.n k = cell (2 * (((1 + 4 : ℕ) : ℝ) * stepSide S G.n)) (cornerPt S G.n k) :=
    fun S hn k => tildeIter_stepCube S hn k 4
  have hsub : ∀ (S : SeqDom) (hn : G.n ≤ S.k) (k : Fin 4 → Fin (stepQ S G.n)), cube4 S G.n k ⊆ cube0 S G.n k := by
    intro S hn k y hy
    rw [e4 S hn k, mem_cell] at hy
    rw [cube0_eq_cell S hn k, mem_cell]
    have := stepSide_pos S G.n
    push_cast at hy
    linarith only [hy, this]
  obtain ⟨-, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  by_cases h0 : G.T.ef x ∈ cube0 G.S G.n k
  · rw [e4 G.S hmk k, e4 G.S' hmk' _, stepSide_corr hmM G.n]
    exact cell_cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX (by positivity) h0
  · refine ⟨fun h => ?_, fun h => absurd (hsub G.S hmk k h) h0⟩
    have h1 : G.τ.map x ∈ G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := hsub G.S' hmk' _ h
    rw [← hWW] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    obtain ⟨hWX, -⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
    have := G.τ.injOn (hWX hy) hx hyx
    exact absurd (this ▸ hy) h0

include hmM hvd hdN hdN' h10 h10' in
/-- **The bonds of `□^{∼4}` and `□'^{∼4}` correspond** at the bonds of `X̂`. -/
theorem cube4_bond_map (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4)
    (hx' : x + CoreLean.unit _ μ ∈ G.X) :
    G.τ.map x ∈ bondsOf (fineSet G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) (G.τ.σ μ) ↔
      x ∈ bondsOf (fineSet G.S (cube4 G.S G.n k)) μ := by
  have e := G.map_add_unit hx hx'
  have h1 := cube4_site_map hmM hvd hdN hdN' h10 h10' k hd hkX hx
  have h2 := cube4_site_map hmM hvd hdN hdN' h10 h10' k hd hkX hx'
  rw [e] at h2
  exact and_congr h1 h2

variable (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s in
/-- **`ζ_□` is carried to the image cube** at a site whose box of the radius `11L^{m_M+n}` lies in `X̂`. -/
theorem cubeStep_zeta (k : Fin 4 → Fin (stepQ G.S G.n)) (hk : IsGood G.S G.n k)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
    {x : Site (SequenceAverages.N0 G.T)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X) :
    zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) (G.τ.map x) =
      zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) x := by
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have h60 : (60 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    exact_mod_cast sixtyP_lt h10
  have h60' : (60 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast sixtyP_lt' hmM h10'
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  exact seqZeta_some_map hmM hvd hdN hdN' hab hab' hMs hMs' (by linarith only [h60, hP0])
    (by linarith only [h60', hP0]) h3s hdeep (Fin.last G.n) k hk _ hk'
    (kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX) hkX

variable {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
  (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
  (q : PairOn (N := N) G.S (cube0 G.S G.n k))
  (q' : PairOn (N := N) G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
  (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
  (hGc : IsClosed Gg.mats) {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good)
  (hSame : Q.P.SameNumbers P₀) (c : CubeChart Q G.n G.hjk k)
  (c' : CubeChart (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX))
  (hB : ‖CubeChart.B Q G.n G.hjk k q‖ < Q.P.C_d * cubeEps G.S Q)
  (hBl : ∀ d, CubeChart.B Q G.n G.hjk k q d ∈ Gg.lieC)

variable [G.DirFixed]

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hU hGc P₀ hP₀ hSame hB hBl in
/-- **The three forms of the number `𝖼^{Z_τ}_τ` correspond at the bonds of `X̂`**: `𝔥`, `𝐀' = Ad_Θ𝓗` on `□^{∼4}` and
`δ𝐀 = Ad_Θ(ζ_□𝓗)`, for `𝓗` carried on `X̂` and the gauges `g`, `g'` of the charts, at a bond whose first end has its
box of the radius `11L^{m_M+n}` in `X̂` (the hypothesis `hhA` of `boxInt_map`). -/
theorem cubeStep_forms (hk : IsGood G.S G.n k) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
    {α₀ α₁ : ℝ} {xb : Site (SequenceAverages.N0 G.S)} {xb' : Site (SequenceAverages.N0 G.S')}
    (g : CubeGauge Q G.n G.hjk k α₀ α₁ xb)
    (g' : CubeGauge (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX) α₀ α₁ xb')
    (hgw : ∀ q U A', g.w q U A' = c.w q U) (hgw' : ∀ q U A', g'.w q U A' = c'.w q U)
    (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
    (A' : XBonds G.S (cube0 G.S G.n k) → Matrix (Fin N) (Fin N) ℂ)
    (A'' : XBonds G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) → Matrix (Fin N) (Fin N) ℂ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
    (hH : ∀ y ∈ G.X, ∀ ν, H' ν (G.τ.map y) = H ν y)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) (hx' : x + CoreLean.unit _ μ ∈ G.X)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X) :
    c'.h q' μ (G.τ.map x) = c.h q μ x ∧
      cubeAp G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) (cubeTheta g' q' U' A'') H' μ (G.τ.map x) =
        cubeAp G.S G.n k (cubeTheta g q U A') H μ x ∧
      cubeFieldA G.S' (cubeTheta g' q' U' A'')
          (zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) H' μ
          (G.τ.map x) =
        cubeFieldA G.S (cubeTheta g q U A') (zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) H μ x := by
  have hd := deep_of_F3 hab hR k hsub
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hΘ : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cube0 G.S G.n k →
      cubeTheta g' q' U' A'' (G.τ.map y) = cubeTheta g q U A' y := fun y hy =>
    cubeStep_theta hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX Q hmcS q q' hU hGc P₀ hP₀ hSame c c' hB hBl g g'
      hgw hgw' U U' A' A'' hy
  have h4sub : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cube4 G.S G.n k → G.T.ef y ∈ cube0 G.S G.n k :=
    fun y hy => RetainedSmallField.cube4_sub_cube0 G.S hmk k hy
  refine ⟨cubeStep_h hmM hvd hdN hdN' h10 h10' hGc hab hR k hsub hkX Q hmcS P₀ hP₀ hSame c c' q q' hU hB hBl hx μ,
    cubeAp_map _ _ H H' μ (by
      have := cube4_bond_map hmM hvd hdN hdN' h10 h10' k hd hkX hx μ hx'
      rwa [G.σ_fix] at this)
      (fun hb => hΘ x (h4sub x hb.1)) (hH x hx μ),
    cubeFieldA_map _ _ _ _ H H' μ (cubeStep_zeta hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s k hk hkX hk' hdeep)
      (fun hz => hΘ x (zeta_ne_cube0 G.S hmk k hk hz)) (hH x hx μ)⟩

end WGrid
end GridMaps
end CoreLean
