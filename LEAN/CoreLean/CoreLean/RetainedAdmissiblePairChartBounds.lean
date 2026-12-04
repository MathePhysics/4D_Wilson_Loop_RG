import CoreLean.RetainedAdmissiblePairLevels
import CoreLean.RetainedAdmissiblePairChain
import CoreLean.RetainedAdmissibleBlockBond
import CoreLean.RelativeAverageG

/-! Logarithm and mean domains of the complex-pair chart. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  LatticeKappa RelativeAverage PairConcrete RetainedGauge SFBounds BlockPaths
  RegularAverages AverageHolo NormedSpace AxialReference AxialStraightLattice RetainedCloseTransports
  StraightExtension
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem hol_lpath_congr_on_box {h : ℕ} (hSize : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4}
    {V W : Config N n} (hVW : ∀ ν z, BoxBond y h μ ν z → V ν z = W ν z)
    (x : Pts h) (Γ Γ' : Ords (offP h x)) :
    V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') =
    W.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') := by
  let D := fun z : Site n => Bm y h z ∨ Bp y h μ z
  have hval := val_eq_of_pos (S := D) (fun ν z h₀ h₁ => hVW ν z ⟨h₀, h₁⟩)
  have hrv (γ : List (Bond n)) (hγ : ∀ t ∈ γ, D t.site ∧ D t.plus)
      (t : Bond n) (ht : t ∈ rv γ) : D t.site ∧ D t.plus := by
    have h' := hγ _ (mem_rv_iff.1 ht)
    rw [Bond.rev_site, Bond.rev_plus] at h'
    exact ⟨h'.2, h'.1⟩
  have hseg : ∀ t ∈ segZ μ y ((2 * h + 1 : ℕ) : ℤ), D t.site ∧ D t.plus := by
    have h' := (paths_in (y := y) hSize μ (inM_zero h) [] List.nodup_nil).2.2
    rwa [ofs_zero] at h'
  have hnd (s : Ords (offP h x)) : (ordG h x s).Nodup :=
    (ordG_perm h x s).nodup_iff.2 (by decide)
  refine hol_congr_of _ fun t ht => ?_
  have hEnds : D t.site ∧ D t.plus := by
    simp only [lpath, List.mem_append] at ht
    rcases ht with ((ht | ht) | ht) | ht
    · exact (paths_in hSize μ (offP_inM h x) _ (hnd Γ)).1 t ht
    · exact (paths_in hSize μ (offP_inM h x) [] List.nodup_nil).2.2 t ht
    · exact hrv _ (paths_in hSize μ (offP_inM h x) _ (hnd Γ')).2.1 t ht
    · exact hrv _ hseg t ht
  exact hval t hEnds.1 hEnds.2

set_option maxHeartbeats 1200000 in
-- Fix the radius on the reference torus and transfer it through a unitary local gauge.
/-- A small move of the real local field satisfies an arbitrary smaller
logarithm radius on the average loops and the initial mean quotients. -/
theorem smallMove_log_domains (h : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} [NeZero n] (V W : Config N n),
      V.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4) (α b : ℝ),
      0 ≤ α → α ≤ δ → 0 ≤ b → b ≤ δ →
      (∀ ν σ z, PlaqIn (boxR y (loD h) (hiD h μ μ)) ν σ z →
        hs ((plaq V ν σ z : Mat) - 1) ≤ α) →
      ∀ (A : Form1 N n), (∀ ν z, BoxBond y h μ ν z → ‖A ν z‖ ≤ b) →
        (∀ ν z, BoxBond y h μ ν z → W ν z = moveC V A ν z) →
        (∀ x Γ Γ', ‖(W.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
          y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : Mat) - 1‖ ≤ r) ∧
        (∀ x i, ‖(quotG W y h x i : Mat) - 1‖ ≤ r) := by
  classical
  choose c hc hcond using fun μ : Fin 4 => uniform_condG (N := N) hr h μ
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun μ _ => hc μ
  let K := redK N h
  have hK : 0 < K := by dsimp only [K]; linarith [four_le_redK N h]
  let δ := min (c₀ / (2 * K)) (1 / (8 * K))
  refine ⟨δ, lt_min (by positivity) (by positivity), ?_⟩
  intro n _ V W hV hSize y μ α b hα hαδ hb hbδ hP A hA hW
  have hSize' : 4 * h + 2 ≤ n := by omega
  obtain ⟨X, hX, _, hEq, _, _⟩ := reduce_box_supp hV hSize y μ hα hb hαδ hbδ
    (min_le_right _ _) hP A hA
  have hX₀ : ‖X‖ < c μ := by
    have e : K * δ ≤ c₀ / 2 := calc
      _ ≤ K * (c₀ / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
      _ = _ := by field_simp
    exact (hX.trans e).trans_lt ((by linarith : c₀ / 2 < c₀).trans_le
      (Finset.inf'_le _ (Finset.mem_univ μ)))
  have hCharts := hcond μ y X 0 hX₀ (by simpa using hc μ)
  let u := uG V y h
  have hu (z : Site n) : IsU (u z) := hol_unitary' V hV _
  have hLoc (ν : Fin 4) (z : Site n) (hz : BoxBond y h μ ν z) : (W.gauge u) ν z = UX X ν z := by
    simp only [Config.gauge, hW ν z hz]
    exact hEq ν z hz
  refine ⟨?_, ?_⟩
  · intro x Γ Γ'
    have e := hol_lpath_congr_on_box hSize' hLoc x Γ Γ'
    rw [hol_lpath_gauge] at e
    rw [← norm_Ad_sub_one (hu y), e]
    exact hCharts.l0 x Γ Γ'
  · intro x i
    have H₀ : ∀ q : Pts h, ∀ Γ, holG (W.gauge u) y h q Γ = holG (UX X) y h q Γ :=
      holG_local hSize' (fun ν z hz hz' => hLoc ν z ⟨Or.inl hz, Or.inl hz'⟩)
    have e : quotG (W.gauge u) y h x i = u y * quotG W y h x i * (u y)⁻¹ := by
      simp only [quotG, holG_gauge]
      group
    rw [← norm_Ad_sub_one (hu y), ← e]
    simpa only [quotG, H₀] using hCharts.q0 x i

local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

theorem expsG_bound_of_quot {V : Config N n} {h : ℕ} {z : Site n} {x : Pts h}
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4096)
    (hQ : ∀ i, ‖(quotG V z h x i : Mat) - 1‖ ≤ r) :
    ‖expsG V z h x‖ ≤ 2 * r := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * r)).2 fun i => ?_
  change ‖(1 / Complex.I : ℂ) • LogM (quotG V z h x i : Mat)‖ ≤ _
  simp only [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le ((hQ i).trans (hr'.trans (by norm_num)))).trans (by linarith [hQ i])

theorem admissiblePair_analyticChart_of_groupChart (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4096)
    (hChart : AdmissibleTransformationGroupChart S .mean U W p r) :
    AdmissibleTransformationAnalyticChart S .mean U W p := by
  have hLoop (j : ℕ) {V : Config N (nn (hS S) S.mT S.k j)}
      (hV : BlockAveragingGroupChart S p j r V) : BlockAveragingChart S p j V :=
    fun μ y hy hy' x Γ Γ' => (hV μ y hy hy' x Γ Γ').trans_lt (hr'.trans_lt (by norm_num))
  have hTrans (j : ℕ) {V : Config N (nn (hS S) S.mT S.k j)}
      (hV : BlockTransportGroupChart S .mean p j r V) : BlockTransportChart S .mean p j V := by
    intro y hy
    exact ⟨fun x i => (hV y hy x i).trans_lt (hr'.trans_lt (by norm_num)),
      fun x => (expsG_bound_of_quot hr hr' (hV y hy x)).trans_lt (by linarith)⟩
  intro j hj
  obtain ⟨hU, hW, hF, hTU, hTW, hTF, hR⟩ := hChart j hj
  exact ⟨hLoop j hU, hLoop j hW, hLoop j hF, hTrans j hTU, hTrans j hTW, hTrans j hTF,
    fun y hy x => (hR y hy x).trans_lt (hr'.trans_lt (by norm_num))⟩

theorem admissiblePair_groupChart_mono (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {r r' : ℝ} (hr : r ≤ r')
    (hChart : AdmissibleTransformationGroupChart S .mean U W p r) :
    AdmissibleTransformationGroupChart S .mean U W p r' := by
  intro j hj
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hChart j hj
  exact ⟨fun μ y hy hy' x Γ Γ' => (h₁ μ y hy hy' x Γ Γ').trans hr,
    fun μ y hy hy' x Γ Γ' => (h₂ μ y hy hy' x Γ Γ').trans hr,
    fun μ y hy hy' x Γ Γ' => (h₃ μ y hy hy' x Γ Γ').trans hr,
    fun y hy x i => (h₄ y hy x i).trans hr,
    fun y hy x i => (h₅ y hy x i).trans hr,
    fun y hy x i => (h₆ y hy x i).trans hr,
    fun y hy x => (h₇ y hy x).trans hr⟩

set_option maxHeartbeats 950000 in
-- Transport the chart through equality of the fine bonds in the determining block.
theorem admissiblePair_groupChart_of_agreement (S : SeqDom) (p : BPt S) (U U' W W' : Cfg[S])
    (hUU : AgreesOnDeterminingBlock S p 0 U U') (hWW : AgreesOnDeterminingBlock S p 0 W W')
    {r : ℝ} (hChart : AdmissibleTransformationGroupChart S .mean U W p r) :
    AdmissibleTransformationGroupChart S .mean U' W' p r := by
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro j hj
  have hdU := averaged_congr_on_determining_block S p hSize hUU j hj.le
  have hdW := averaged_congr_on_determining_block S p hSize hWW j hj.le
  have hdF := (admissibleFactorData_congr_on_determining_block S .mean p hSize hUU hWW j hj.le).1
  have loop (V V' : Config N (nn (hS S) S.mT S.k j))
      (he : AgreesOnDeterminingBlock S p j V V')
      (hr : BlockAveragingGroupChart S p j r V) : BlockAveragingGroupChart S p j r V' := by
    intro μ y hy hy' x Γ Γ'
    have hm (z : Level[S,j]) (hz : Bm (embedSite[S] j y) (hS S) z ∨
        Bp (embedSite[S] j y) (hS S) μ z) : levelPoint S j z ∈ S.Δy p.val := by
      rcases hz with hz | hz
      · exact bm_mem_determining_block S p hj y hy z hz
      · exact bm_mem_determining_block S p hj (y + unit _ μ) hy' z
          (bp_is_next_bm S (hj.trans_le p.property.1) (hSize j hj) y μ z hz)
    have hg := hol_lpath_congr_on_box (hSize j hj) (V := V) (W := V')
      (fun ν z hb => he ν z (hm z hb.1) (hm _ hb.2)) x Γ Γ'
    rw [← hg]
    exact hr μ y hy hy' x Γ Γ'
  have hol (V V' : Config N (nn (hS S) S.mT S.k j))
      (he : AgreesOnDeterminingBlock S p j V V') (y : Level[S,j + 1])
      (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
      ∀ x Γ, holG V (embedSite[S] j y) (hS S) x Γ =
        holG V' (embedSite[S] j y) (hS S) x Γ := holG_local (hSize j hj) (fun μ z hz hz' =>
        he μ z (bm_mem_determining_block S p hj y hy z hz)
          (bm_mem_determining_block S p hj y hy _ hz'))
  have tr (V V' : Config N (nn (hS S) S.mT S.k j)) (he : AgreesOnDeterminingBlock S p j V V')
      (hr : BlockTransportGroupChart S .mean p j r V) :
      BlockTransportGroupChart S .mean p j r V' := by
    intro y hy x i
    simpa only [quotG, hol V V' he y hy] using hr y hy x i
  obtain ⟨hU, hW, hF, hTU, hTW, hTF, hR⟩ := hChart j hj
  refine ⟨loop _ _ hdU hU, loop _ _ hdW hW, loop _ _ hdF hF,
    tr _ _ hdU hTU, tr _ _ hdW hTW, tr _ _ hdF hTF, ?_⟩
  intro y hy x
  have hEq (V V' : Config N (nn (hS S) S.mT S.k j))
      (he : AgreesOnDeterminingBlock S p j V V') :
      blockTransport .mean V (embedSite[S] j y) (hS S) x =
        blockTransport .mean V' (embedSite[S] j y) (hS S) x :=
    blockTransport_congr_on_block .mean (hSize j hj) (fun μ z hz hz' =>
      he μ z (bm_mem_determining_block S p hj y hy z hz)
        (bm_mem_determining_block S p hj y hy _ hz')) x
  simpa only [hEq _ _ hdF, hEq _ _ hdU] using hR y hy x

set_option maxHeartbeats 1500000 in
-- Read the physical one-step block as the first cell of its two-block chart bond.
/-- The local orders determine the exact relative transport, mean site
factor, and reference adjoint bounds of the physical chain. -/
theorem pairChainStepData_of_order_levels [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (S : SeqDom) (p : BPt S) (U₀ : Cfg[S]) (A H : Forms[S]) (c : Fin 4 → ℤ)
    {α t' t C₁ C₂ r : ℝ} (hU₀ : IsGField G U₀) (hα : 0 ≤ α)
    (ht' : 0 ≤ t') (ht : 0 ≤ t) (hC₂ : 0 ≤ C₂)
    (hCentre : LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1 = crd S p.val.1 p.val.2)
    (hChart : AdmissiblePairOrderLevels G S U₀ A H p.val.1 0 c α t' t C₂)
    (hMean : ∀ {m : ℕ} [NeZero m] {V : Config N m} {z : Site m} {h : ℕ} {x : Pts h},
      IsGField G V → (∀ i, ‖(quotG V z h x i : Mat) - 1‖ ≤ r) → trans V z h x ∈ G.carrier)
    (hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ min r (1 / 131072))
    (hSmallA : 2 ^ 9 * (S.L : ℝ) * (4 * (2 * C₂ + 5) * t') ≤ 1 / 4096)
    (hSmallH : 2 ^ 9 * (S.L : ℝ) * (2 * t) ≤ 1 / 2048)
    (hSmallF : C₂ * t ≤ 1 / 32)
    (hC₁ : 384 * (S.L : ℝ) ≤ C₁)
    (hC₁' : 192 * (S.L : ℝ) * (4 * (2 * C₂ + 5)) ≤ C₁)
    (hLog : 7 * C₁ * t < Real.log 2)
    (hRatio : 2 * (384 * (S.L : ℝ) * t) ≤ r) (hr : r ≤ 1 / 4096) :
    let U := moveC U₀ A
    let W := moveC U H
    PairChainStepData S p U W C₁ C₂ t' t ∧
    ∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
      ∀ q : Pts (hS S),
        ‖((blockTransport .mean (admissibleFactorData S .mean U W j).1
          (embedSite[S] j y) (hS S) q *
          (blockTransport .mean (averaged S U j) (embedSite[S] j y) (hS S) q)⁻¹ : GLN) : Mat) - 1‖ ≤ r := by
  intro U W
  let h := hS S
  let J := p.val.1
  let base := LevelsBridge.baseOf h S.mT S.k c J
  let V := VBchain h S.mT S.k G U₀
  let C := 4 * (2 * C₂ + 5)
  let D := rawBaseLevelForm S G U₀ A
  let B := BchainV h S.mT S.k (averaged S U) H
  let F := admissibleFactorData S .mean U W
  have hV := VBchain_mem h S.mT S.k G hGc U₀ hU₀
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hC₁0 : 0 ≤ C₁ := (by positivity : 0 ≤ 384 * (S.L : ℝ)).trans hC₁
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hc : ((2 * h + 1 : ℕ) : ℝ) = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  have hD₀ (j : ℕ) : 0 ≤ decay S p j := by unfold decay; positivity
  have hD₁ (j : ℕ) : decay S p j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hAt (j : ℕ) (hj : j < p.val.1) (y : Level[S,j + 1])
      (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
      let z := embedSite[S] j y
      let Tu := fun q => blockTransport .mean (averaged S U j) z h q
      let Tf := fun q => blockTransport .mean (F j).1 z h q
      BlockTransportCovariant .mean (F j).1 (F j).2 z h ∧
      (∀ q, ∃ T : Mat, Tf q * (Tu q)⁻¹ = expU (Complex.I • T) ∧
        ‖T‖ ≤ 384 * (S.L : ℝ) * t * decay S p j) ∧
      (∀ q X, ‖Ad (Tu q)⁻¹ X‖ ≤ Real.exp ((4 * C₂ + 2 * C₁) * t' * decay S p j) * ‖X‖) := by
    intro z Tu Tf
    have hjk := hj.trans_le p.property.1
    have hSize := RetainedInteriorAveragesStep.level_size S hjk
    have hSize' : 4 * h + 2 ≤ nn h S.mT S.k j := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans hSize
    obtain ⟨w, hw, _, he⟩ := determiningBlock_img S p c hCentre (j + 1) (Nat.succ_le_of_lt hj) y hy
    have hz : z = img h (base j) j w := by
      change up h S.mT S.k j y = _
      rw [he]
      exact LevelsBridge.up_img _ _ _ base j hjk
        (LevelsBridge.base_up _ _ _ c J j hj hjk) w hw.1
    have hBlockSub : block z h ⊆ boxR (img h (base j) j w) (loD h) (hiD h 0 0) := by
      rintro u ⟨v, hv, rfl⟩
      refine ⟨v, ?_, by rw [hz]⟩
      intro i
      have hi := hv i
      simp only [AxialReference.loB, loD, hiD] at hi ⊢
      split_ifs <;> omega
    have hPV : PlaqBound (V j) (block z h) (Real.sqrt N * (2 * α)) := by
      intro μ ν x _ hx
      have hPla := hChart.1.2.1 j hj 0 w hw μ ν x
        ⟨hBlockSub hx.1, hBlockSub hx.2.1, hBlockSub hx.2.2.1, hBlockSub hx.2.2.2⟩
      have hd : (((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (J - j)) ≤ 1 := by
        rw [hc]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
      exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left
        (hPla.trans (by nlinarith [mul_le_of_le_one_right hα hd])) (Real.sqrt_nonneg _))
    have hBox (μ : Fin 4) (x : Level[S,j]) (hx : Bm z h x) (hx' : Bm z h (x + unit _ μ)) :
        averaged S U j μ x = moveC (V j) (D j) μ x ∧
        (F j).1 μ x = moveC (averaged S U j) (B j) μ x ∧
        ‖D j μ x‖ ≤ C * t' * decay S p j ∧ ‖B j μ x‖ ≤ 2 * t * decay S p j := by
      have hb : BoxBond (img h (base j) j w) h 0 μ x := by rw [← hz]; exact ⟨Or.inl hx, Or.inl hx'⟩
      obtain ⟨r, hr, h₀, h₁, rfl⟩ := box_site hSize (base j) hw.1 hw.2.1 hw.2.2 hb
      obtain ⟨hBase, hDn, hNorm, hBn⟩ := hChart.2.2.1 j hj.le μ r ⟨hr, h₀, h₁⟩
      rw [hc] at hDn hBn
      exact ⟨hBase, hNorm, hDn, hBn⟩
    have hε₀ : 0 ≤ C * t' * decay S p j := mul_nonneg (mul_nonneg hC₀ ht') (hD₀ j)
    have hε₁ : 0 ≤ 2 * t * decay S p j := mul_nonneg (by positivity) (hD₀ j)
    have hS₀ : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * (C * t' * decay S p j) ≤ 1 / 4096 := by
      rw [hc]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by dsimp only [C]; positivity) (hD₁ j)) (by positivity)).trans hSmallA
    have hS₁ : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * (2 * t * decay S p j) ≤ 1 / 2048 := by
      rw [hc]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (hD₁ j)) (by positivity)).trans hSmallH
    have hM (q : Pts h) := pair_moved_mean_transport_on_block G (V j) (averaged S U j) (F j).1
      (hV j) z h hSize' q (D j) (B j) (by positivity) hε₀ hε₁ hPV
      (hSmallP.trans (min_le_right _ _)) hBox hS₀ hS₁
    have hZmem : levelPoint S j z ∈ S.Δy p.val := by
      change levelPoint S j (embedSite[S] j y) ∈ _
      rwa [levelPoint_up S hjk]
    obtain ⟨w', hw', _, he'⟩ := determiningBlock_img S p c hCentre j hj.le z hZmem
    obtain ⟨Z, hZ, hZn⟩ := hChart.2.2.2 j hj.le w' hw'.1 hw'.2.1
    rw [← he'] at hZ
    rw [hc] at hZn
    have hZsmall : ‖Z‖ ≤ 1 / 32 := hZn.trans
      ((mul_le_of_le_one_right (by positivity) (hD₁ j)).trans hSmallF)
    refine ⟨?_, ?_, ?_⟩
    · intro q
      apply blockTransport_gauge .mean
      refine ⟨fun X => ?_, fun q i => ?_⟩
      · rw [hZ]
        exact (RetainedGaugedBound.norm_adjoint_of_small_exp Z X hZsmall).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg X))
      · exact (norm_le_pi_norm _ i).trans ((hM q).2.2.trans (by norm_num))
    · intro q
      obtain ⟨Y, hY, hYn⟩ := (hM q).1
      rw [hc] at hYn
      exact ⟨Y, hY, by convert hYn using 1 <;> ring⟩
    · intro q X
      have hReal : trans (V j) z h q ∈ G.carrier := by
        apply hMean (hV j)
        intro i
        have hr' := pair_ratio_bound (V j) (V j) (hV j).gauge (hV j).gauge z h q
          (by positivity) hPV le_rfl (by intros; simp)
          (ordG h q (enumG h q i)) (ordG h q (firstG h q)) (ordG_perm h q _) (ordG_perm h q _)
        exact hr'.trans (by simpa using hSmallP.trans (min_le_left _ _))
      have hS' : 2 ^ 9 * ((2 * h + 1 : ℕ) : ℝ) * (C * t' * decay S p j) ≤ 1 / 2048 :=
        hS₀.trans (by norm_num)
      obtain ⟨⟨Y, hY, hYn⟩, _, _⟩ := pair_moved_mean_transport_on_block G (V j) (V j)
        (averaged S U j) (hV j) z h hSize' q 0 (D j) (by positivity) le_rfl hε₀ hPV
        (hSmallP.trans (min_le_right _ _)) (fun μ w hw hw' => by
          simp only [RelativeAverage.moveC_zero, Pi.zero_apply, norm_zero, le_refl, and_true, true_and]
          exact ⟨(hBox μ w hw hw').1, (hBox μ w hw hw').2.2.1⟩) (by norm_num) hS'
      change Tu q * (trans (V j) z h q)⁻¹ = _ at hY
      have htEq : Tu q = expU (Complex.I • Y) * trans (V j) z h q := by
        rw [← hY, inv_mul_cancel_right]
      rw [htEq, _root_.mul_inv_rev, Ad_mul, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hReal), expU_inv]
      rw [← smul_neg]
      refine (norm_Ad_exp_le (-Y) X).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 ?_) (norm_nonneg X))
      rw [norm_neg]
      rw [hc] at hYn
      have hle := mul_le_mul_of_nonneg_right hC₁' (mul_nonneg ht' (hD₀ j))
      dsimp only [C] at hYn
      nlinarith [mul_nonneg (mul_nonneg hC₂ ht') (hD₀ j)]
  have hLog' (j : ℕ) : 384 * (S.L : ℝ) * t * decay S p j < Real.log 2 := by
    have hC := mul_le_mul_of_nonneg_right hC₁ ht
    have ht' : 384 * (S.L : ℝ) * t * decay S p j ≤ 384 * (S.L : ℝ) * t :=
      mul_le_of_le_one_right (by positivity) (hD₁ j)
    linarith [mul_nonneg hC₁0 ht]
  refine ⟨?_, ?_⟩
  · intro j hj x hx
    let y := RetainedInteriorParentChain.parent S j x
    have hYmem := RetainedGauge.parent_mem_determining_block S p hj x hx
    obtain ⟨hCov, hStep, hAdj⟩ := hAt j hj y hYmem
    let q := parentCoordinate S j x
    have hCoeff : 384 * (S.L : ℝ) * t * decay S p j ≤ 7 * C₁ * t * decay S p j := by
      have e := mul_le_mul_of_nonneg_right hC₁ (mul_nonneg ht (hD₀ j))
      nlinarith [mul_nonneg (mul_nonneg hC₁0 ht) (hD₀ j)]
    choose T hT hTn using hStep
    obtain ⟨Y, hY, hYn⟩ := RetainedGaugedBound.expMeanLog_of_exponents S _ T
      (hLog' j) hT hTn
    exact ⟨hCov, ⟨Y, T q, hY, hT q, hYn.trans hCoeff, (hTn q).trans hCoeff⟩, hAdj q⟩
  · intro j hj y hy q
    obtain ⟨T, hT, hTn⟩ := (hAt j hj y hy).2.1 q
    rw [hT, expU_val]
    have he : ‖Complex.I • T‖ ≤ 384 * (S.L : ℝ) * t :=
      (by simpa only [norm_I_smul'] using hTn :
        ‖Complex.I • T‖ ≤ 384 * (S.L : ℝ) * t * decay S p j).trans
          (mul_le_of_le_one_right (by positivity) (hD₁ j))
    have he' : 384 * (S.L : ℝ) * t ≤ 1 := by linarith
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans
      ((exp_sub_one_le_two_mul (norm_nonneg _) he he').trans hRatio)

set_option maxHeartbeats 1800000 in
-- All three fields are expressed as small moves of the same real level.
/-- The same quantitative levels control the logarithm arguments of the
raw averages, normalized averages, mean transports and site factors. -/
theorem pair_group_chart_of_order_levels [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) {r C₂ : ℝ} (hr : 0 < r) (hC₂ : 0 ≤ C₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (p : BPt S) (U₀ : Cfg[S]) (A H : Forms[S]) (c : Fin 4 → ℤ) (α t' t : ℝ),
      IsGField G U₀ → 0 ≤ α → α ≤ δ → 0 ≤ t' → t' ≤ δ → 0 ≤ t → t ≤ δ →
      LevelsBridge.baseOf (hS S) S.mT S.k c p.val.1 p.val.1 = crd S p.val.1 p.val.2 →
      AdmissiblePairOrderLevels G S U₀ A H p.val.1 0 c α t' t C₂ →
      let U := moveC U₀ A
      let W := moveC U H
      (∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
        ∀ q : Pts (hS S),
          ‖((blockTransport .mean (admissibleFactorData S .mean U W j).1
            (embedSite[S] j y) (hS S) q *
            (blockTransport .mean (averaged S U j) (embedSite[S] j y) (hS S) q)⁻¹ : GLN) : Mat) - 1‖ ≤ r) →
      AdmissibleTransformationGroupChart S .mean U W p r := by
  obtain ⟨δbox, hδbox, hMove⟩ := smallMove_log_domains (N := N) h hr
  let C := 4 * (2 * C₂ + 5)
  let K := 2 * (C + 2)
  let J := K + C₂
  let Q := 6 * J
  let δ := min (δbox / (2 * (Q + 1))) (1 / (3072 * (J + 1)))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨δ, lt_min (by positivity) (by positivity), ?_⟩
  intro S hEq p U₀ A H c α t' t hU₀ hα hαδ ht' ht'δ ht htδ hCentre hChart U W hRatio
  subst h
  let h := hS S
  let n := p.val.1
  let base := LevelsBridge.baseOf h S.mT S.k c n
  let V := VBchain h S.mT S.k G U₀
  let V' := averaged S U
  let W' := averaged S W
  let D := rawBaseLevelForm S G U₀ A
  let B := BchainV h S.mT S.k V' H
  let F := admissibleFactorData S .mean U W
  let E := fun j μ x => psi (B j μ x) (D j μ x)
  let R := fun j μ x => unitRatioExponent (W' j μ x) (V j μ x)
  let s := t + t'
  have hs : 0 ≤ s := add_nonneg ht ht'
  have hsδ : s ≤ 2 * δ := by dsimp only [s]; linarith
  have hSmall : 1536 * (J * s) ≤ 1 := by
    have hs' : s ≤ 1 / (1536 * (J + 1)) := by
      have hδ' : δ ≤ 1 / (3072 * (J + 1)) := min_le_right _ _
      convert hsδ.trans (mul_le_mul_of_nonneg_left hδ' (show (0 : ℝ) ≤ 2 by norm_num)) using 1
      field_simp <;> ring
    have he := (le_div_iff₀ (show 0 < 1536 * (J + 1) by positivity)).1 hs'
    nlinarith
  have hBox : Q * s ≤ δbox := by
    have hs' : s ≤ δbox / (Q + 1) := by
      have hδ' : δ ≤ δbox / (2 * (Q + 1)) := min_le_left _ _
      convert hsδ.trans (mul_le_mul_of_nonneg_left hδ' (show (0 : ℝ) ≤ 2 by norm_num)) using 1
      field_simp <;> ring
    have he := (le_div_iff₀ (show 0 < Q + 1 by positivity)).1 hs'
    nlinarith
  have hαbox : 2 * α ≤ δbox := by
    have e := (le_div_iff₀ (show 0 < 2 * (Q + 1) by positivity)).1
      (hαδ.trans (min_le_left _ _ : δ ≤ _))
    nlinarith [mul_nonneg hα hQ]
  have hV := VBchain_mem h S.mT S.k G hGc U₀ hU₀
  have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  let a := fun j => (((2 * h + 1 : ℕ) : ℝ) ^ (n - j))⁻¹
  have ha (j : ℕ) : 0 ≤ a j := by dsimp only [a]; positivity
  have ha' (j : ℕ) : a j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hMoves (j : ℕ) (hj : j ≤ n) (μ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n 0 j x μ) :
      let z := img h (base j) j x
      (V' j μ z = moveC (V j) (D j) μ z ∧ ‖D j μ z‖ ≤ Q * s) ∧
      ((F j).1 μ z = moveC (V j) (E j) μ z ∧ ‖E j μ z‖ ≤ Q * s) ∧
      (W' j μ z = moveC (V j) (R j) μ z ∧ ‖R j μ z‖ ≤ Q * s) := by
    intro z
    obtain ⟨hD, hDn, hE, hBn⟩ := hChart.2.2.1 j hj μ x hx
    have hD' : ‖D j μ z‖ ≤ C * s := hDn.trans (by
      have he := mul_le_of_le_one_right (mul_nonneg hC ht') (ha' j)
      dsimp only [s]
      linarith [mul_nonneg hC ht])
    have hB' : ‖B j μ z‖ ≤ 2 * s := hBn.trans (by
      have he := mul_le_of_le_one_right (show 0 ≤ 2 * t by positivity) (ha' j)
      dsimp only [s]
      linarith)
    have hDsmall : ‖D j μ z‖ ≤ 1 / 32 := by
      dsimp only [J, K] at hSmall
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1536 by norm_num) hC₂) hs,
        mul_nonneg hC hs]
    have hBsmall : ‖B j μ z‖ ≤ 1 / 256 := by
      dsimp only [J, K] at hSmall
      nlinarith [mul_nonneg hC₂ hs, mul_nonneg hC hs]
    have hE' : (F j).1 μ z = moveC (V j) (E j) μ z := by
      rw [hE]
      simp only [moveC, hD, ← mul_assoc]
      rw [expU_mul_expU (by linarith [log_two_gt_eighth])]
    have hEn : ‖E j μ z‖ ≤ K * s := by
      dsimp only [E]
      have h := norm_psi_le' (hBsmall.trans (by norm_num)) hDsmall
      have hp := mul_le_mul_of_nonneg_right hBsmall (norm_nonneg (D j μ z))
      dsimp only [K]
      nlinarith only [h, hp, hD', hB', hs]
    let x' := x + Lz h ^ j • Pi.single μ 1
    have hz' : z + unit _ μ = img h (base j) j x' := img_unit (base j) hx.1 μ
    obtain ⟨Z, hZ, hZn⟩ := hChart.2.2.2 j hj x hx.1 hx.2.1
    obtain ⟨Z', hZ', hZn'⟩ := hChart.2.2.2 j hj x' (lat_add_smul hx.1 _) hx.2.2
    have hF (Y : Mat) (hY : ‖Y‖ ≤ C₂ * t * a j) : ‖Y‖ ≤ J * s := by
      have he := mul_le_of_le_one_right (mul_nonneg hC₂ ht) (ha' j)
      dsimp only [J, s]
      nlinarith [mul_nonneg hC₂ ht', mul_nonneg hK hs]
    have hW' : W' j μ z =
        expU (Complex.I • Z) * (expU (Complex.I • E j μ z) * V j μ z) *
          (expU (Complex.I • Z'))⁻¹ := by
      rw [show W' j = (F j).1.gauge (F j).2 from
        averaged_eq_gauge_factorData S .mean U W j (hj.trans p.property.1)]
      rw [Config.gauge, hz', hZ, hZ', hE']
      rfl
    have hJ₀ : 0 ≤ J * s := by positivity
    have hEn' : ‖E j μ z‖ ≤ J * s := hEn.trans (by dsimp only [J]; nlinarith [mul_nonneg hC₂ hs])
    obtain ⟨hR, hRn⟩ := rawBase_exp G (hV j μ z) hJ₀
      (hF _ hZn) hEn' (hF _ hZn') hSmall hW'
    exact ⟨⟨hD, hD'.trans (by dsimp only [Q, J, K]; nlinarith [mul_nonneg hC₂ hs, mul_nonneg hC hs])⟩,
      ⟨hE', hEn'.trans (by dsimp only [Q]; nlinarith)⟩, ⟨hR, by dsimp only [Q]; nlinarith⟩⟩
  intro j hj
  have hjk := hj.trans_le p.property.1
  have hSize := RetainedInteriorAveragesStep.level_size S hjk
  have hApply (T : Config N (nn h S.mT S.k j)) (A' : Form1 N (nn h S.mT S.k j))
      (hT : ∀ μ x, RB h n 0 j x μ → let z := img h (base j) j x;
        T μ z = moveC (V j) A' μ z ∧ ‖A' μ z‖ ≤ Q * s)
      (μ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n 0 (j + 1) x μ) :=
    hMove (V j) T (hV j).gauge hSize (img h (base j) j x) μ (2 * α) (Q * s)
      (by positivity) hαbox (by positivity) hBox
      (fun ρ σ z hz =>
        (hChart.1.2.1 j hj μ x hx ρ σ z hz).trans (by
          have ht : (((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (n - j)) ≤ 1 :=
            pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
          nlinarith [mul_le_of_le_one_right hα ht]))
      A'
      (fun ρ z hz => by
        obtain ⟨w, hw, h₀, h₁, rfl⟩ := box_site hSize (base j) hx.1 hx.2.1 hx.2.2 hz
        exact (hT ρ w ⟨hw, h₀, h₁⟩).2)
      (fun ρ z hz => by
        obtain ⟨w, hw, h₀, h₁, rfl⟩ := box_site hSize (base j) hx.1 hx.2.1 hx.2.2 hz
        exact (hT ρ w ⟨hw, h₀, h₁⟩).1)
  have hUp (y : Level[S,j + 1]) (x : Fin 4 → ℤ) (hx : BoxGeometry.Lat (Lz h) (j + 1) x)
      (he : y = img h (base (j + 1)) (j + 1) x) :
      embedSite[S] j y = img h (base j) j x := by
    rw [he]
    exact LevelsBridge.up_img _ _ _ base j hjk
      (LevelsBridge.base_up _ _ _ c n j hj hjk) x hx
  have hLoops (T : Config N (nn h S.mT S.k j)) (A' : Form1 N (nn h S.mT S.k j))
      (hT : ∀ μ x, RB h n 0 j x μ → let z := img h (base j) j x;
        T μ z = moveC (V j) A' μ z ∧ ‖A' μ z‖ ≤ Q * s) :
      BlockAveragingGroupChart S p j r T := by
    intro μ y hy hy' q Γ Γ'
    obtain ⟨x, hx, he⟩ := determiningBlock_img_bond S p c hCentre
      (j + 1) (Nat.succ_le_of_lt hj) y μ hy hy'
    rw [hUp y x hx.1 he]
    exact (hApply T A' hT μ x hx).1 q Γ Γ'
  have hTrans (T : Config N (nn h S.mT S.k j)) (A' : Form1 N (nn h S.mT S.k j))
      (hT : ∀ μ x, RB h n 0 j x μ → let z := img h (base j) j x;
        T μ z = moveC (V j) A' μ z ∧ ‖A' μ z‖ ≤ Q * s) :
      BlockTransportGroupChart S .mean p j r T := by
    intro y hy q i
    obtain ⟨x, hx, _, he⟩ := determiningBlock_img S p c hCentre
      (j + 1) (Nat.succ_le_of_lt hj) y hy
    rw [hUp y x hx.1 he]
    exact (hApply T A' hT 0 x hx).2 q i
  exact ⟨hLoops (V' j) (D j) (fun μ x hx => (hMoves j hj.le μ x hx).1),
    hLoops (W' j) (R j) (fun μ x hx => (hMoves j hj.le μ x hx).2.2),
    hLoops (F j).1 (E j) (fun μ x hx => (hMoves j hj.le μ x hx).2.1),
    hTrans (V' j) (D j) (fun μ x hx => (hMoves j hj.le μ x hx).1),
    hTrans (W' j) (R j) (fun μ x hx => (hMoves j hj.le μ x hx).2.2),
    hTrans (F j).1 (E j) (fun μ x hx => (hMoves j hj.le μ x hx).2.1), hRatio j hj⟩

end
end CoreLean.RetainedAdmissiblePair
