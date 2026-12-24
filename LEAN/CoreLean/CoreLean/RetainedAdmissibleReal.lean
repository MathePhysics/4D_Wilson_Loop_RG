module

public import CoreLean.RetainedAdmissibleChartDomain
public import CoreLean.RetainedCloseTransports
public import CoreLean.RelAvgLie

@[expose] public section

/-! Real admissible factors, obtained from the close transport theorem. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open RelativeAverage LatticePaths LatticeKappa BlockPaths RegularAverages RetainedCloseTransports
open AxialStraightLattice BoxGeometry LevelsBridge SFBounds AxialReference
open PairConcrete WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem val_move_ratio_le {n : ℕ} [NeZero n] (G : GaugeGroup N)
    (U : Config N n) (B : Form1 N n) (hU : IsGField G U) (hB : ∀ μ x, B μ x ∈ G.lie)
    (y : Site n) (h : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hNorm : ∀ μ x, x ∈ block y h → x + unit n μ ∈ block y h → ‖B μ x‖ ≤ ε)
    (b : Bond n) (hb : b.site ∈ block y h) (hb' : b.plus ∈ block y h) :
    ‖((((AverageHolo.moveC U B).val b * (U.val b)⁻¹) : GLN) : Mat) - 1‖ ≤ 2 * ε := by
  let V := AverageHolo.moveC U B
  have hV : IsGField G V := fun μ x => G.carrier.mul_mem (exp_mem_of_lie G (hB μ x)) (hU μ x)
  have hExp (μ : Fin 4) (x : Site n) (hx₀ : x ∈ block y h) (hx₁ : x + unit n μ ∈ block y h) :
      ‖((expU (Complex.I • B μ x) : GLN) : Mat) - 1‖ ≤ 2 * ε := by
    rw [expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans
      (exp_sub_one_le_two_mul (norm_nonneg _)
        (by simpa [norm_smul] using hNorm μ x hx₀ hx₁) (hε.trans (by norm_num)))
  rcases b with ⟨x, μ, pos⟩
  cases pos
  · have h₀ : x - unit n μ ∈ block y h := hb'
    have h₁ : x - unit n μ + unit n μ ∈ block y h := by simpa using hb
    let g := U μ (x - unit n μ)
    let v := V μ (x - unit n μ)
    change ‖((v⁻¹ * (g⁻¹)⁻¹ : GLN) : Mat) - 1‖ ≤ _
    have hUg : IsU g := G.unitary _ (hU μ _)
    have hUv : IsU v := G.unitary _ (hV μ _)
    have hu : IsU (v * g⁻¹) := hUv.mul hUg.inv
    have he : v⁻¹ * (g⁻¹)⁻¹ = g⁻¹ * (v * g⁻¹)⁻¹ * g := by group
    have hNormConj : ‖((g⁻¹ * (v * g⁻¹)⁻¹ * g : GLN) : Mat) - 1‖ =
        ‖(((v * g⁻¹)⁻¹ : GLN) : Mat) - 1‖ := by
      simpa only [inv_inv] using norm_conj_sub_one' (h := (v * g⁻¹)⁻¹) hUg.inv
    rw [he, hNormConj, norm_inv_sub_one' hu]
    change ‖((expU (Complex.I • B μ (x - unit n μ)) * g * g⁻¹ : GLN) : Mat) - 1‖ ≤ _
    rw [mul_inv_cancel_right]
    exact hExp μ _ h₀ h₁
  · have h₁ : x + unit n μ ∈ block y h := hb'
    change ‖((expU (Complex.I • B μ x) * U μ x * (U μ x)⁻¹ : GLN) : Mat) - 1‖ ≤ _
    rw [mul_inv_cancel_right]
    exact hExp μ x hb h₁

/-- For a genuinely real perturbation each one-step site factor is in
the gauge group. The logarithms are justified by close mean transports. -/
theorem siteFactor_mem_of_real (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), IsGField G V →
      ∀ (B : Form1 N n), (∀ μ x, B μ x ∈ G.lie) → ∀ (y : Site n) (h : ℕ), 1 ≤ h →
      let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
      BlockHolonomies.PlaqBoundHS V (block y h) (δ / (200 * Real.sqrt N * L ^ 2)) →
      (∀ μ x, x ∈ block y h → x + unit n μ ∈ block y h → ‖B μ x‖ ≤ δ / (48 * Real.pi * L)) →
      siteFactor V B y h ∈ G.carrier := by
  obtain ⟨δ₀, hδ₀, hc⟩ := retained_close_transports G hGc
  let δ := min δ₀ (1 / 16)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro n _ V hV B hB y h hh L hP hNorm
  let W := AverageHolo.moveC V B
  have hW : IsGField G W := fun μ x => G.carrier.mul_mem (exp_mem_of_lie G (hB μ x)) (hV μ x)
  let ε := δ / (48 * Real.pi * L)
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hPos : 0 < 48 * Real.pi * L := by positivity
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  have hε : ε ≤ 1 / 2 := by
    dsimp only [ε]
    apply (div_le_iff₀ hPos).2
    nlinarith [mul_le_mul_of_nonneg_left hL Real.pi_pos.le, Real.pi_gt_three]
  have hEq : 2 * ε = δ / (24 * Real.pi * L) := by
    dsimp [ε]
    ring
  have ht := hc δ hδ (min_le_left _ _) V W y h (2 * ε) hh
    (fun b _ _ => ⟨hV.val_mem b, hW.val_mem b⟩) hP
    (val_move_ratio_le G V B hV hB y h hε hNorm) (le_of_eq hEq)
  choose Z hZmem hZexp hZnorm using fun x => (ht x).2.2
  have hn (x : Pts h) : ‖Z x‖ < Real.log 2 := by
    have h := hZnorm x
    rw [hEq] at h
    have hBound : 48 * Real.pi * L * (δ / (24 * Real.pi * L)) = 2 * δ := by
      field_simp
      ring
    linarith [Real.log_two_gt_d9]
  have hLog (x : Pts h) :
      LogM ((trans W y h x * (trans V y h x)⁻¹ : GLN) : Mat) = Complex.I • Z x := by
    rw [hZexp x, expU_val, LogM_exp (by simpa [norm_smul] using hn x)]
  have hZsum : (((L ^ 4)⁻¹ : ℝ) : ℂ) • (∑ x : Pts h, Z x) ∈ G.lie :=
    G.smul_mem_lie (sum_mem_lie G hGc Finset.univ _ (fun x _ => hZmem x)) _
  have hFactor : siteFactor V B y h =
      expU (Complex.I • ((((L ^ 4)⁻¹ : ℝ) : ℂ) • ∑ x, Z x)) := by
    unfold siteFactor
    change expU ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x,
      LogM ((trans W y h x * (trans V y h x)⁻¹ : GLN) : Mat)) = _
    have hScalar : ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) = (((L ^ 4)⁻¹ : ℝ) : ℂ) := by
      dsimp [L]
      push_cast
      rfl
    rw [Finset.sum_congr rfl (fun x _ => hLog x), ← Finset.smul_sum, hScalar, smul_comm]
  rw [hFactor]
  exact exp_mem_of_lie G hZsum

private theorem expsG_real_move_bound (G : GaugeGroup N)
    {n : ℕ} [NeZero n] (V : Config N n) (hV : IsGField G V)
    (B : Form1 N n) (hB : ∀ μ x, B μ x ∈ G.lie) (y : Site n) (h : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hHalf : δ ≤ 1 / 2)
    (hP : BlockHolonomies.PlaqBoundHS V (block y h) δ)
    (hNorm : ∀ μ x, x ∈ block y h → x + unit n μ ∈ block y h → ‖B μ x‖ ≤ δ)
    (hSmall : (6 * (h : ℝ) ^ 2 * Real.sqrt N + 16 * h) * δ ≤ 1 / 2048)
    (x : Pts h) (i : Fin (nG h x)) :
    ‖expsG (AverageHolo.moveC V B) y h x i‖ ≤ 1 / 1024 := by
  let W := AverageHolo.moveC V B
  have hW : IsGField G W := fun μ x => G.carrier.mul_mem (exp_mem_of_lie G (hB μ x)) (hV μ x)
  let β := Real.sqrt N * δ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hPl : PlaqBound V (block y h) β := by
    intro μ ν z _ hz
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hP _ _ _ hz) (by positivity))
  have hPair := pair_ratio_bound V W hV.gauge hW.gauge y h x hβ hPl
    (by positivity : 0 ≤ 2 * δ) (val_move_ratio_le G V B hV hB y h hHalf hNorm)
    (ordG h x (enumG h x i)) (ordG h x (firstG h x)) (ordG_perm h x _) (ordG_perm h x _)
  have hBound : 6 * (h : ℝ) ^ 2 * β + 8 * (h : ℝ) * (2 * δ) ≤ 1 / 2048 := by
    dsimp only [β]
    convert hSmall using 1 <;> ring
  have he := hPair.trans hBound
  unfold expsG holG
  rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le (he.trans (by norm_num))).trans (by linarith)
/-- The relative fluctuations remain real and their accumulated factors
belong to the gauge group on the entire two-block chart. -/
theorem gchainV_real_of_local_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m k n : ℕ), n ≤ k → ∀ (d : Fin 4) (c : Fin 4 → ℤ),
      (∀ l < n, 4 * h + 4 ≤ nn h m k l) →
      ∀ (V : ∀ l, Config N (nn h m k l)), (∀ l, IsGField G (V l)) →
      ∀ (A : Form1 N (nn h m k 0)), (∀ ρ z, A ρ z ∈ G.lie) →
      let base := baseOf h m k c n
      let B := BchainV h m k V A
      (∀ l < n, ∀ ρ x, RB h n d (l + 1) x ρ →
        ∀ μ ν z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ ν z →
          hs ((plaq (V l) μ ν z : Mat) - 1) ≤ δ) →
      (∀ l < n, ∀ ρ x, RB h n d l x ρ → ‖B l ρ (img h (base l) l x)‖ ≤ δ) →
      ∀ l ≤ n,
        (∀ ρ x, RB h n d l x ρ → B l ρ (img h (base l) l x) ∈ G.lie) ∧
        ∀ x, Lat (Lz h) l x → Rg h n d l x →
          gchainV h m k V A l (img h (base l) l x) ∈ G.carrier := by
  classical
  obtain ⟨δS, hδS, hSite⟩ := siteFactor_mem_of_real G hGc
  choose δRel hδRel hRel using fun ρ : Fin 4 => relative_average_lie G hGc h ρ
  let δRelmin := Finset.univ.inf' Finset.univ_nonempty δRel
  have hRpos : 0 < δRelmin := (Finset.lt_inf'_iff _).2 fun ρ _ => hδRel ρ
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hN : 0 < Real.sqrt N := Real.sqrt_pos_of_pos (by exact_mod_cast NeZero.pos N)
  let δ := min (δRelmin / 2) (min (δS / (200 * Real.sqrt N * L ^ 2)) (δS / (48 * Real.pi * L)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro m k n hn d c hSize V hVG A hA base B hP hB
  let g := gchainV h m k V A
  have hCap (ρ : Fin 4) : δ < δRel ρ := by
    have hMin : δRelmin ≤ δRel ρ := Finset.inf'_le _ (Finset.mem_univ ρ)
    have hSmall : δ ≤ δRelmin / 2 := min_le_left _ _
    linarith only [hRpos, hMin, hSmall]
  have hUp (l : ℕ) (hl : l < n) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x) :
      up h m k l (img h (base (l + 1)) (l + 1) x) = img h (base l) l x :=
    up_img h m k base l (hl.trans_le hn) (base_up h m k c n l hl (hl.trans_le hn)) x hx
  intro l
  induction l with
  | zero => exact fun _ => ⟨fun ρ x _ => hA ρ _, fun _ _ _ => G.carrier.one_mem⟩
  | succ l ih =>
    intro hl
    have hlt := Nat.lt_of_succ_le hl
    have hSize' : 4 * h + 2 ≤ nn h m k l := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hSize l hlt)
    obtain ⟨ihB, ihg⟩ := ih hlt.le
    have hLocal (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n d (l + 1) x ρ) :
        ∀ ν z, BoxBond (img h (base l) l x) h ρ ν z →
          B l ν z ∈ G.lie ∧ ‖B l ν z‖ ≤ δ := by
      intro ν z hz
      obtain ⟨w, hw, h₀, h₁, rfl⟩ := box_site (hSize l hlt) (base l) hx.1 hx.2.1 hx.2.2 hz
      exact ⟨ihB ν w ⟨hw, h₀, h₁⟩, hB l hlt ν w ⟨hw, h₀, h₁⟩⟩
    have hRestrict (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n d (l + 1) x ρ) :
        let B' := restrictF (B l) (InBoxB (img h (base l) l x) h ρ)
        (∀ ν z, B' ν z ∈ G.lie) ∧ ‖B'‖ ≤ δ := by
      intro B'
      refine ⟨?_, norm_restrictF_box_le hδ.le (fun ν z hz => (hLocal ρ x hx ν z hz).2)⟩
      intro ν z
      by_cases hz : BoxBond (img h (base l) l x) h ρ ν z
      · have he : B' ν z = B l ν z := restrictF_box_apply _ hz
        rw [he]
        exact (hLocal ρ x hx ν z hz).1
      · have he : B' ν z = 0 := restrictF_box_apply' _ hz
        rw [he]
        exact G.zero_mem_lie
    refine ⟨?_, ?_⟩
    · intro ρ x hx
      let z := img h (base l) l x
      let B' := restrictF (B l) (InBoxB z h ρ)
      obtain ⟨hBReal, hBn⟩ := hRestrict ρ x hx
      have hNext := hRel ρ (V l) (hVG l) (hSize l hlt) z δ 0 hδ.le le_rfl (hCap ρ).le (hδRel ρ).le
        (hP l hlt ρ x hx) 0 (fun _ _ => G.zero_mem_lie) (fun _ _ _ => by simp)
        B' hBReal ((norm_restrictF_le _ _).trans_lt (hBn.trans_lt (hCap ρ)))
      rw [RelativeAverage.moveC_zero] at hNext
      have hE : relLog (V l) (B l) z ρ h = relLog (V l) B' z ρ h := by
        unfold relLog
        rw [relAvg_local hSize' (fun ν z h₀ h₁ => ⟨rfl, (restrictF_box_apply (B l) ⟨h₀, h₁⟩).symm⟩)]
      change relLog (V l) (B l) (up h m k l (img h (base (l + 1)) (l + 1) x)) ρ h ∈ _
      rw [hUp l hlt x hx.1, hE]
      exact hNext
    · intro x hx hR
      let y := img h (base l) l x
      obtain ⟨w, b, hw, h₀, h₁, he⟩ := rg_end_img (base l) hl hx hR
      let z := img h (base l) l w
      let B' := restrictF (B l) (InBoxB z h d)
      have hRB : RB h n d (l + 1) w d := ⟨hw, h₀, h₁⟩
      obtain ⟨hBReal, _⟩ := hRestrict d w hRB
      have hSubset (p : Site (nn h m k l)) (hp : p ∈ block y h) :
          p ∈ boxR z (loD h) (hiD h d d) := by
        obtain ⟨v, hv, rfl⟩ := hp
        refine ⟨endW h d b + v, ?_, ?_⟩
        · intro σ
          have hn := hv σ
          simp only [AxialReference.loB, loD, hiD, Pi.add_apply, endW, Pi.single_apply] at hn ⊢
          cases b <;> by_cases hσ : σ = d <;> simp [hσ] at hn ⊢ <;> omega
        · change ofs y v = ofs z (endW h d b + v)
          dsimp only [y, z]
          rw [he, ofs_ofs]
      have hPla : BlockHolonomies.PlaqBoundHS (V l) (block y h)
          (δS / (200 * Real.sqrt N * L ^ 2)) := by
        intro μ ν z hz
        exact (hP l hlt d w hRB μ ν z
          ⟨hSubset _ hz.1, hSubset _ hz.2.1, hSubset _ hz.2.2.1, hSubset _ hz.2.2.2⟩).trans
          ((min_le_right _ _).trans (min_le_left _ _))
      have hBB (p : Site (nn h m k l)) (hp : p ∈ block y h) : Bm y h p := by
        obtain ⟨v, hv, rfl⟩ := hp
        exact bm_ofs hSize' hv
      have hBoxes (ν : Fin 4) (p : Site (nn h m k l)) (hp : Bm y h p) (hp' : Bm y h (p + unit _ ν)) :
          BoxBond z h d ν p := by
        change Bm (img h (base l) l x) h p at hp
        change Bm (img h (base l) l x) h (p + unit _ ν) at hp'
        rw [he] at hp hp'
        exact boxBond_of_end hSize' b hp hp'
      have hBn (ν : Fin 4) (p : Site (nn h m k l))
          (hp : p ∈ block y h) (hp' : p + unit _ ν ∈ block y h) :
          ‖B' ν p‖ ≤ δS / (48 * Real.pi * L) := by
        have hBox := hBoxes ν p (hBB p hp) (hBB _ hp')
        have he : B' ν p = B l ν p := restrictF_box_apply _ hBox
        rw [he]
        exact (hLocal d w hRB ν p hBox).2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hStep : siteFactor (V l) (B l) y h ∈ G.carrier := by
        rw [siteFactor_local hSize' (fun ν z hz hz' => ⟨rfl,
          (restrictF_box_apply (B l) (hBoxes ν z hz hz')).symm⟩)]
        exact hSite (V l) (hVG l) B' hBReal y h hh hPla hBn
      change g l (up h m k l (img h (base (l + 1)) (l + 1) x)) *
        siteFactor (V l) (B l) (up h m k l (img h (base (l + 1)) (l + 1) x)) h ∈ _
      rw [hUp l hlt x hx]
      exact G.carrier.mul_mem (ihg x (CoreLean.AxialStraightLattice.lat_le hx) (rg_mono hR)) hStep

private lemma chart_anchor (h n : ℕ) : RB h n 0 n 0 0 := by
  have hH : Hw h n n = 0 := by simp [Hw]
  have hPow := pow_nonneg (Lz_pos h).le n
  refine ⟨by intro σ; simp, ?_, ?_⟩
  · intro σ
    simp only [Pi.zero_apply, hH, neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
  · intro σ
    simp only [zero_add, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hH, neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
/-- Real small fields over a regular base give group-valued site factors
and the physical mean-transport covariance domains. -/
theorem admissibleFactors_and_domains_of_real_of_local_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ → ∀ W : Set (Site (SequenceAverages.N0 S)),
      AdmissibilityPlaquettesOn S U₀ W α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      (∀ μ x, A μ x ∈ G.lie) →
      (∀ y : BPt S, determiningSiteFactor S U₀ A y ∈ G.carrier) ∧
      ∀ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) →
        ∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u y := by
  classical
  obtain ⟨δC, C₁, hδC, hC₁, hChart⟩ := admissibleFactorData_weighted_chart_at_of_local_plaquettes G hGc h hh
  obtain ⟨δR, hδR, hReal⟩ := gchainV_real_of_local_chart G hGc h hh
  let C : ℝ := 6 * (h : ℝ) ^ 2 * Real.sqrt N + 16 * h + 1
  let ε : ℝ := 1 / (2048 * C)
  let δ := min δC (min (δR / 2) (ε / 2))
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨δ, lt_min hδC (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU W hLocal ht htδ A hA hRealA
  subst h
  let h := hS S
  let m := S.mT
  let k := S.k
  let a : ℝ := (S.L : ℝ) ^ 2 * α
  let b : ℝ := (S.L : ℝ) * t
  let A' := aC S • A
  let V := VBchain h m k G U₀
  let B := BchainV h m k V A'
  let g := gchainV h m k V A'
  let F := admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A')
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hA' (μ x) : A' μ x ∈ G.lie := G.smul_mem_lie (hRealA μ x) (a0 S)
  have hRa : 2 * a ≤ δR := by
    have ha := hαδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hRb : 2 * b ≤ δR := by
    have hb := htδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hεa : 2 * a ≤ ε := by
    have ha := hαδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hεb : 2 * b ≤ ε := by
    have hb := htδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hK (l : ℕ) : ((L ^ 2)⁻¹) ^ l ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hChartAt (n : ℕ) (hn : n ≤ k) (y : Site (nn h m k n)) (hy : levelPoint S n y ∈ S.Ω n) :
      ∃ c : Fin 4 → ℤ, baseOf h m k c n n = y ∧ AdmissibleChartLevels G S U₀ A' n 0 c a b :=
    (hChart S rfl hSize hRM U₀ α t hα (hαδ.trans (min_le_left _ _)) hU W hLocal ht
      (htδ.trans (min_le_left _ _)) A hA n hn y hy).1
  have hAllReal (n : ℕ) (hn : n ≤ k) (c : Fin 4 → ℤ)
      (hp : AdmissibleChartLevels G S U₀ A' n 0 c a b) :
      let base := baseOf h m k c n
      ∀ l ≤ n,
        (∀ ρ x, RB h n 0 l x ρ → B l ρ (img h (base l) l x) ∈ G.lie) ∧
        ∀ x, Lat (Lz h) l x → Rg h n 0 l x → g l (img h (base l) l x) ∈ G.carrier := by
    apply hReal m k n hn 0 c (fun l _ => hSize l) V (VBchain_mem h m k G hGc U₀ hU) A' hA'
    · intro l hl ρ x hx μ ν z hz
      exact (hp.2.1 l hl ρ x hx μ ν z hz).trans
        ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by dsimp [a]; positivity) (hK _))
          (by norm_num)).trans hRa)
    · intro l hl ρ x hx
      exact (hp.2.2.1 l hl.le ρ x hx).trans
        ((mul_le_of_le_one_right (by dsimp [b]; positivity)
          (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans hRb)
  refine ⟨?_, ?_⟩
  · intro p
    let n := p.val.1
    let y := crd S n p.val.2
    have hyΩ : levelPoint S n y ∈ S.Ω n := by
      rw [levelPoint_crd S p.property.1 p.property.2.1.2]
      exact p.property.2.1.1
    obtain ⟨c, hc, hp⟩ := hChartAt n p.property.1 y hyΩ
    let base := baseOf h m k c n
    have hTop : img h (base n) n 0 = y := by
      rw [img, show qt h n 0 = 0 by funext σ; simp [qt], ofs_zero]
      exact hc
    have he := hp.2.2.2 n le_rfl 0 (chart_anchor h n).1 (chart_anchor h n).2.1
    change (F n).2 (img h (base n) n 0) = g n (img h (base n) n 0) at he
    change (F n).2 y ∈ G.carrier
    rw [← hTop, he]
    exact (hAllReal n p.property.1 c hp n le_rfl).2 0 (chart_anchor h n).1 (chart_anchor h n).2.1
  · intro u hu p j hj y hy
    let n := j + 1
    let z := up h m k j y
    have hjk := hj.trans_le p.property.1
    have hn := hjk.succ_le
    have hyΩ : levelPoint S n y ∈ S.Ω n :=
      S.Ω_anti hj.succ_le
        (S.Δ_subset_Ω p.property.1 p.property.2.1.2 p.property.2.1.1 (S.mem_Δy.mp hy).1)
    obtain ⟨c, hc, hp⟩ := hChartAt n hn y hyΩ
    let base := baseOf h m k c n
    have hBasej : base j = z := by
      have he : up h m k j (base n) = base j := base_up h m k c n j (lt_add_one j) hjk
      have hc' : base n = y := hc
      rw [hc'] at he
      exact he.symm
    have hCentre : img h (base j) j 0 = z := by
      rw [img, show qt h j 0 = 0 by funext σ; simp [qt], ofs_zero, hBasej]
    have hAnchor : RB h n 0 (j + 1) 0 0 := chart_anchor h n
    have hGFactor : (F j).2 z ∈ G.carrier := by
      have hx₀ := CoreLean.AxialStraightLattice.lat_le hAnchor.1
      have hx₁ := rg_mono hAnchor.2.1
      have he := hp.2.2.2 j (Nat.le_succ _) 0 hx₀ hx₁
      change (F j).2 (img h (base j) j 0) = _ at he
      rw [← hCentre, he]
      exact (hAllReal n hn c hp j (Nat.le_succ _)).2 0 hx₀ hx₁
    let B' := restrictF (B j) (InBoxB z h 0)
    have hSize' : 4 * h + 2 ≤ nn h m k j := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hSize j)
    have hbBox (μ q) (hq : BoxBond z h 0 μ q) :
        (F j).1 μ q = AverageHolo.moveC (V j) (B j) μ q ∧ B j μ q ∈ G.lie ∧ ‖B j μ q‖ ≤ ε := by
      rw [← hCentre] at hq
      obtain ⟨w, hw, hw₀, hw₁, rfl⟩ := box_site (hSize j) (base j)
        hAnchor.1 hAnchor.2.1 hAnchor.2.2 hq
      have hw' : RB h n 0 j w μ := ⟨hw, hw₀, hw₁⟩
      refine ⟨(hp.1 j (Nat.le_succ _) μ w hw').2, (hAllReal n hn c hp j (Nat.le_succ _)).1 μ w hw', ?_⟩
      exact (hp.2.2.1 j (Nat.le_succ _) μ w hw').trans
        ((mul_le_of_le_one_right (by dsimp [b]; positivity)
          (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans hεb)
    have hBReal (μ q) : B' μ q ∈ G.lie := by
      by_cases hq : BoxBond z h 0 μ q
      · have he : B' μ q = B j μ q := restrictF_box_apply _ hq
        rw [he]; exact (hbBox μ q hq).2.1
      · have he : B' μ q = 0 := restrictF_box_apply' _ hq
        rw [he]; exact G.zero_mem_lie
    have hb (q : Site (nn h m k j)) (hq : q ∈ block z h) : Bm z h q := by
      obtain ⟨v, hv, rfl⟩ := hq
      exact bm_ofs hSize' hv
    have hNorm (μ q) (hq : q ∈ block z h) (hq' : q + unit _ μ ∈ block z h) :
        ‖B' μ q‖ ≤ ε := by
      have hqBox : BoxBond z h 0 μ q := ⟨Or.inl (hb _ hq), Or.inl (hb _ hq')⟩
      have he : B' μ q = B j μ q := restrictF_box_apply _ hqBox
      rw [he]
      exact (hbBox μ q hqBox).2.2
    have hSigma (q : Site (nn h m k j)) (hq : q ∈ block z h) : q ∈ boxR z (loD h) (hiD h 0 0) := by
      obtain ⟨v, hv, rfl⟩ := hq
      refine ⟨v, fun μ => ?_, rfl⟩
      have hq := hv μ
      simp only [AxialReference.loB, loD, hiD] at hq ⊢
      split_ifs <;> constructor <;> omega
    have hPlaq : BlockHolonomies.PlaqBoundHS (V j) (block z h) ε := by
      intro μ ν q hq
      have hBox : PlaqIn (boxR z (loD h) (hiD h 0 0)) μ ν q :=
        ⟨hSigma _ hq.1, hSigma _ hq.2.1, hSigma _ hq.2.2.1, hSigma _ hq.2.2.2⟩
      rw [← hCentre] at hBox
      exact (hp.2.1 j (lt_add_one j) 0 0 hAnchor μ ν q hBox).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by dsimp [a]; positivity) (hK _)) (by norm_num)).trans hεa)
    have hεhalf : ε ≤ 1 / 2 := by
      dsimp [ε, C]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [show 0 ≤ (6 : ℝ) * (h : ℝ) ^ 2 * Real.sqrt N by positivity]
    have hεsmall : (6 * (h : ℝ) ^ 2 * Real.sqrt N + 16 * h) * ε ≤ 1 / 2048 := by
      have hLe : 6 * (h : ℝ) ^ 2 * Real.sqrt N + 16 * h ≤ C := by
        dsimp [C, h]
        linarith
      refine (mul_le_mul_of_nonneg_right hLe hε.le).trans_eq ?_
      dsimp only [ε]
      field_simp
    have hX (x : Pts h) (i : Fin (nG h x)) :
        ‖expsG (F j).1 z h x i‖ ≤ 1 / 1024 := by
      have he : ∀ ν q, Bm z h q → Bm z h (q + unit _ ν) →
          (F j).1 ν q = AverageHolo.moveC (V j) B' ν q := by
        intro ν q hq hq'
        have hqBox : BoxBond z h 0 ν q := ⟨Or.inl hq, Or.inl hq'⟩
        have hqB : B' ν q = B j ν q := restrictF_box_apply _ hqBox
        rw [(hbBox ν q hqBox).1]
        simp only [AverageHolo.moveC, hqB]
      rw [expsG_local hSize' he]
      exact expsG_real_move_bound G (V j) (VBchain_mem h m k G hGc U₀ hU j)
        B' hBReal z h hε.le hεhalf hPlaq hNorm hεsmall x i
    change BlockTransportGaugeDomain .mean (averaged S (AverageHolo.moveC U₀ A') j)
        (u ∘ SFCov.ups h m k j) z h ∧ BlockTransportGaugeDomain .mean (F j).1 (F j).2 z h
    refine ⟨⟨fun X => ?_, fun x i => ?_⟩, ⟨fun X => ?_, hX⟩⟩
    · change ‖Ad (u (SFCov.ups h m k j z)) X‖ ≤ _
      rw [SmallPlaquettes.norm_Ad_unitary G (hu _)]
      linarith [norm_nonneg X]
    · rw [averaged_eq_gauge_factorData S .mean U₀ (AverageHolo.moveC U₀ A') j hjk.le, expsG_gauge]
      change ‖Ad ((F j).2 z) (expsG (F j).1 z h x i)‖ ≤ _
      rw [SmallPlaquettes.norm_Ad_unitary G hGFactor]
      exact hX x i
    · rw [SmallPlaquettes.norm_Ad_unitary G hGFactor]
      linarith [norm_nonneg X]

/-- Real site factors and transport domains for a whole-torus regular reference. -/
theorem admissibleFactors_and_domains_of_real (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      (∀ μ x, A μ x ∈ G.lie) →
      (∀ y : BPt S, determiningSiteFactor S U₀ A y ∈ G.carrier) ∧
      ∀ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) →
        ∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u y := by
  obtain ⟨δ,hδ,hChart⟩ := admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc h hh
  refine ⟨δ,hδ,?_⟩
  intro S hS hSize hRM U₀ α t hα hαδ hU
  exact hChart S hS hSize hRM U₀ α t hα hαδ hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α hU)

end

end CoreLean.RetainedGauge
