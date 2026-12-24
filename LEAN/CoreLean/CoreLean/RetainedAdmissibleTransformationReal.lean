module

public import CoreLean.RetainedAdmissibleTransformation

@[expose] public section

/-! Real preservation of the admissible transformation on its local logarithm charts. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage PairConcrete
open LatticePaths BlockPaths AxialReference LatticeKappa AverageHolo
open StraightExtension RegularAverages RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

private def IsGFieldOnDeterminingBlock (S : SeqDom) (p : BPt S) (j : ℕ)
    (G : GaugeGroup N) (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ z, levelPoint S j z ∈ S.Δy p.val →
    levelPoint S j (z + unit _ μ) ∈ S.Δy p.val → V μ z ∈ G.carrier

private def LogChartMem (G : GaugeGroup N) (r : ℝ) : Prop :=
  ∀ {W : GLN}, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
    (1 / Complex.I) • LogM (W : Mat) ∈ G.lie ∧
      LogM (W : Mat) = Complex.I • ((1 / Complex.I) • LogM (W : Mat))

private def MeanChartMem (G : GaugeGroup N) (r : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {V : Config N n} {z : Site n} {h : ℕ} {x : Pts h}, IsGField G V →
    (∀ i, ‖(quotG V z h x i : Mat) - 1‖ ≤ r) → trans V z h x ∈ G.carrier

/-- The loop logarithms used by the averages on the determining block are
within the real Lie-algebra chart. -/
def BlockAveragingGroupChart (S : SeqDom) (p : BPt S) (j : ℕ) (r : ℝ)
    (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ μ (y : Level[S,j + 1]), levelPoint S (j + 1) y ∈ S.Δy p.val →
    levelPoint S (j + 1) (y + unit _ μ) ∈ S.Δy p.val →
    ∀ x Γ Γ', ‖(V.hol (lpath (embedSite[S] j y) μ (2 * hS S + 1)
      (offP (hS S)) (ordG (hS S)) x Γ Γ') : Mat) - 1‖ ≤ r

/-- The paths used for mean transport have all their quotients in the
group chart. An ordered path is a product of bond values and inverses. -/
def BlockTransportGroupChart (S : SeqDom) (t : TransportRule) (p : BPt S) (j : ℕ) (r : ℝ)
    (V : Config N (nn (hS S) S.mT S.k j)) : Prop :=
  ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
    match t with
    | .mean => ∀ x i, ‖(quotG V (embedSite[S] j y) (hS S) x i : Mat) - 1‖ ≤ r
    | .axial => True

/-- The defining logarithm arguments in one determining block are within
the real group chart of radius r. -/
def AdmissibleTransformationGroupChart (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S]) (p : BPt S) (r : ℝ) : Prop :=
  ∀ j < p.val.1,
    let F := (admissibleFactorData S t U₀ W j).1
    BlockAveragingGroupChart S p j r (averaged S U₀ j) ∧
    BlockAveragingGroupChart S p j r (averaged S W j) ∧
    BlockAveragingGroupChart S p j r F ∧
    BlockTransportGroupChart S t p j r (averaged S U₀ j) ∧
    BlockTransportGroupChart S t p j r (averaged S W j) ∧
    BlockTransportGroupChart S t p j r F ∧
    ∀ (y : Level[S,j + 1]), levelPoint S (j + 1) y ∈ S.Δy p.val →
      ∀ x : Pts (hS S),
        ‖((blockTransport t F (embedSite[S] j y) (hS S) x *
          (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤ r

private theorem avgM_mem_of_log_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    {r : ℝ} (hLog : LogChartMem G r) {n : ℕ} [NeZero n]
    {V : Config N n} (hV : IsGField G V) {z : Site n} {μ : Fin 4} {h : ℕ}
    (hLoop : ∀ x Γ Γ', ‖(V.hol (lpath z μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : Mat) - 1‖ ≤ r) :
    avgM V z μ h ∈ G.carrier := by
  have hβ : betaLog V z μ (2 * h + 1) (offP h) (ordG h) ∈ G.lie := by
    refine sum_mem_lie G hGc _ _ fun x _ => sum_mem_lie G hGc _ _ fun Γ _ =>
      sum_mem_lie G hGc _ _ fun Γ' _ => ?_
    have hwt : Average.wt (fun x : Pts h => Ords (offP h x)) (fun x => Ords (offP h x)) x =
        (((Fintype.card (Pts h) : ℝ) * Fintype.card (Ords (offP h x)) * Fintype.card (Ords (offP h x)))⁻¹ : ℝ) := by
      simp [Average.wt]
    rw [hwt]
    exact G.smul_mem_lie (hLog (hV.hol_mem _) (hLoop x Γ Γ')).1 _
  exact G.carrier.mul_mem (exp_mem_of_lie G hβ) (hV.hol_mem _)

private theorem expMeanLog_mem_of_log_chart (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) {r : ℝ} (hLog : LogChartMem G r) (f : Pts (hS S) → GLN)
    (hF : ∀ x, f x ∈ G.carrier) (hSize : ∀ x, ‖(f x : Mat) - 1‖ ≤ r) :
    expMeanLog S f ∈ G.carrier := by
  let Z (x : Pts (hS S)) := (1 / Complex.I : ℂ) • LogM (f x : Mat)
  let w : ℝ := ((S.L : ℝ) ^ 4)⁻¹
  have hZ : (w : ℂ) • ∑ x, Z x ∈ G.lie := G.smul_mem_lie
    (sum_mem_lie G hGc Finset.univ Z (fun x _ => (hLog (hF x) (hSize x)).1)) w
  have heq : expMeanLog S f = expU (Complex.I • ((w : ℂ) • ∑ x, Z x)) := by
    unfold expMeanLog
    rw [show (fun x => LogM (f x : Mat)) = (fun x => Complex.I • Z x) from funext
      (fun x => (hLog (hF x) (hSize x)).2), ← Finset.smul_sum, smul_comm]
    congr 2
    simp [w, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [heq]
  exact exp_mem_of_lie G hZ

/-- Every bond in an averaging loop stays in its two endpoint blocks. -/
theorem averaging_loop_bonds {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n)
    (z : Site n) (μ : Fin 4) (x : Pts h) (Γ Γ' : Ords (offP h x))
    {b : Bond n} (hb : b ∈ lpath z μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') :
    (Bm z h b.site ∨ Bp z h μ b.site) ∧ (Bm z h b.plus ∨ Bp z h μ b.plus) := by
  have hnd (Θ : Ords (offP h x)) := (ordG_perm h x Θ).nodup_iff.2 (by decide)
  have hseg : ∀ b ∈ segZ μ z ((2 * h + 1 : ℕ) : ℤ),
      (Bm z h b.site ∨ Bp z h μ b.site) ∧ (Bm z h b.plus ∨ Bp z h μ b.plus) := by
    simpa only [ofs_zero] using (paths_in (y := z) hn μ (inM_zero h) [] List.nodup_nil).2.2
  have hrev {γ : List (Bond n)} {b : Bond n} (hb : b ∈ rv γ)
      (hγ : ∀ d ∈ γ, (Bm z h d.site ∨ Bp z h μ d.site) ∧ (Bm z h d.plus ∨ Bp z h μ d.plus)) :
      (Bm z h b.site ∨ Bp z h μ b.site) ∧ (Bm z h b.plus ∨ Bp z h μ b.plus) := by
    have hd := hγ _ (mem_rv_iff.1 hb)
    rw [Bond.rev_site, Bond.rev_plus] at hd
    exact ⟨hd.2, hd.1⟩
  simp only [lpath, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (paths_in hn μ (offP_inM h x) _ (hnd Γ)).1 b hb
  · exact (paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2 b hb
  · exact hrev hb (paths_in hn μ (offP_inM h x) _ (hnd Γ')).2.1
  · exact hrev hb hseg

private theorem loop_hol_local {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n)
    {z : Site n} {μ : Fin 4} {V V' : Config N n}
    (hV : ∀ ν w, (Bm z h w ∨ Bp z h μ w) →
      (Bm z h (w + unit _ ν) ∨ Bp z h μ (w + unit _ ν)) → V ν w = V' ν w)
    (x : Pts h) (Γ Γ' : Ords (offP h x)) :
    V.hol (lpath z μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') =
      V'.hol (lpath z μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') := by
  refine StraightExtension.hol_congr_of _ fun b hb => ?_
  have he := averaging_loop_bonds hn z μ x Γ Γ' hb
  exact val_eq_of_pos hV b he.1 he.2

private theorem one_step_average_mem_on_determining_block
    (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (G : GaugeGroup N) (hGc : IsClosed G.mats) {r : ℝ} (hLog : LogChartMem G r)
    {V : Config N (nn (hS S) S.mT S.k j)} (hV : IsGFieldOnDeterminingBlock S p j G V)
    (hChart : BlockAveragingGroupChart S p j r V) :
    IsGFieldOnDeterminingBlock S p (j + 1) G
      (Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j V) := by
  intro μ y hy hy'
  let z := embedSite[S] j y
  have hMem (x : Level[S,j]) (hx : Bm z (hS S) x ∨ Bp z (hS S) μ x) :
      levelPoint S j x ∈ S.Δy p.val := by
    rcases hx with hx | hx
    · exact bm_mem_determining_block S p hj y hy x hx
    · exact bm_mem_determining_block S p hj (y + unit _ μ) hy' x
        (bp_is_next_bm S (hj.trans_le p.property.1) hSize y μ x hx)
  let localV := SFAnalytic.boxCfg (hS S) V z μ
  have hLocal := SFAnalytic.boxCfg_eq (hS S) V z μ
  have hGroup : IsGField G localV := by
    intro ν x
    simp only [localV, SFAnalytic.boxCfg]
    split_ifs with hx
    · exact hV ν x (hMem x hx.1) (hMem _ hx.2)
    · exact G.carrier.one_mem
  rw [Mcfg_LogM, avgM_local hSize hLocal]
  refine avgM_mem_of_log_chart G hGc hLog hGroup fun x Γ Γ' => ?_
  rw [← loop_hol_local hSize hLocal x Γ Γ']
  exact hChart μ y hy hy' x Γ Γ'

private theorem averaged_mem_on_determining_block
    (S : SeqDom) (p : BPt S) (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (G : GaugeGroup N) (hGc : IsClosed G.mats) {r : ℝ} (hLog : LogChartMem G r)
    {V : Cfg[S]} (hV : IsGFieldOnDeterminingBlock S p 0 G V)
    (hChart : ∀ j < p.val.1, BlockAveragingGroupChart S p j r (averaged S V j)) :
    ∀ j ≤ p.val.1, IsGFieldOnDeterminingBlock S p j G (averaged S V j) := by
  intro j
  induction j with
  | zero => exact fun _ => hV
  | succ j ih =>
    intro hj
    have hl := Nat.lt_of_succ_le hj
    exact one_step_average_mem_on_determining_block S p hl (hSize j hl) G hGc hLog (ih hl.le) (hChart j hl)

private theorem blockTransport_mem_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (G : GaugeGroup N)
    {r : ℝ} (hMean : MeanChartMem G r)
    {V : Config N (nn (hS S) S.mT S.k j)} (hV : IsGFieldOnDeterminingBlock S p j G V)
    (hChart : BlockTransportGroupChart S t p j r V)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : Pts (hS S)) :
    blockTransport t V (embedSite[S] j y) (hS S) x ∈ G.carrier := by
  classical
  let z := embedSite[S] j y
  let localV : Config N (nn (hS S) S.mT S.k j) := fun μ w =>
    if Bm z (hS S) w ∧ Bm z (hS S) (w + unit _ μ) then V μ w else 1
  have hLocal (μ : Fin 4) (w : Level[S,j]) (hw : Bm z (hS S) w)
      (hw' : Bm z (hS S) (w + unit _ μ)) : V μ w = localV μ w := (ite_eq_left ⟨hw, hw'⟩).symm
  have hGroup : IsGField G localV := by
    intro μ w
    simp only [localV]
    split_ifs with hw
    · exact hV μ w (bm_mem_determining_block S p hj y hy w hw.1)
        (bm_mem_determining_block S p hj y hy _ hw.2)
    · exact G.carrier.one_mem
  rw [blockTransport_congr_on_block t hSize hLocal x]
  cases t with
  | axial => exact hGroup.hol_mem _
  | mean =>
    refine hMean hGroup fun i => ?_
    simp only [quotG, ← holG_local hSize hLocal]
    exact hChart y hy x i

private theorem admissibleFactorData_mem_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (G : GaugeGroup N) (hGc : IsClosed G.mats) {r : ℝ}
    (hMean : MeanChartMem G r) (hLog : LogChartMem G r) {U₀ W : Cfg[S]}
    (hU₀ : IsGFieldOnDeterminingBlock S p 0 G U₀) (hW : IsGFieldOnDeterminingBlock S p 0 G W)
    (hChart : AdmissibleTransformationGroupChart S t U₀ W p r) :
    let F := admissibleFactorData S t U₀ W
    ∀ j ≤ p.val.1, IsGFieldOnDeterminingBlock S p j G (F j).1 ∧
      ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val → (F j).2 y ∈ G.carrier := by
  intro F j
  induction j with
  | zero => exact fun _ => ⟨hW, fun _ _ => G.carrier.one_mem⟩
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    obtain ⟨hField, hFactor⟩ := ih hlt.le
    obtain ⟨_, _, hAvg, hTrans₀, _, hTrans, hRatio⟩ := hChart j hlt
    have hBase := averaged_mem_on_determining_block S p hSize G hGc hLog hU₀
      (fun l hl => (hChart l hl).1) j hlt.le
    let v := admissibleStepFactor S t U₀ j (F j).1
    have hStep (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
        v y ∈ G.carrier := by
      refine expMeanLog_mem_of_log_chart S G hGc hLog _ (fun x => ?_) (hRatio y hy)
      have h₀ := blockTransport_mem_on_determining_block S t p hlt (hSize j hlt) G hMean
        hBase hTrans₀ y hy x
      have h₁ := blockTransport_mem_on_determining_block S t p hlt (hSize j hlt) G hMean
        hField hTrans y hy x
      exact G.carrier.mul_mem h₁ (G.carrier.inv_mem h₀)
    have hM := one_step_average_mem_on_determining_block S p hlt (hSize j hlt) G hGc hLog hField hAvg
    refine ⟨?_, ?_⟩
    · intro μ y hy hy'
      exact G.carrier.mul_mem
        (G.carrier.mul_mem (G.carrier.inv_mem (hStep y hy)) (hM μ y hy hy'))
        (G.carrier.inv_mem (G.carrier.inv_mem (hStep _ hy')))
    · intro y hy
      have hy₀ : levelPoint S j (embedSite[S] j y) ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hlt.trans_le p.property.1)]
      exact G.carrier.mul_mem (hFactor _ hy₀) (hStep y hy)

private theorem admissibleTransformation_mem_of_log_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    {r : ℝ} (hMean : MeanChartMem G r) (hLog : LogChartMem G r)
    (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S])
    (hSize : ∀ (p : BPt S) j, j < p.val.1 → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (hU₀ : IsGField G U₀) (hW : IsGField G W)
    (hChart : ∀ p : BPt S, AdmissibleTransformationGroupChart S t U₀ W p r)
    (x : Fine[S]) : admissibleTransformation S t U₀ W x ∈ G.carrier := by
  have hField₀ (p : BPt S) : IsGFieldOnDeterminingBlock S p 0 G U₀ := fun μ y _ _ => hU₀ μ y
  have hField (p : BPt S) : IsGFieldOnDeterminingBlock S p 0 G W := fun μ y _ _ => hW μ y
  refine admissibleTransformation_mem_of_block_data S t U₀ W G (fun p => ?_) (fun p j hj y hy => ?_) x
  · exact (admissibleFactorData_mem_on_determining_block S t p (hSize p) G hGc hMean hLog
      (hField₀ p) (hField p) (hChart p) p.val.1 le_rfl).2 _ (determining_centre_mem S p)
  · let z := parent S j y
    let w := parentCoordinate S j y
    have hz := parent_mem_determining_block S p hj y hy
    have hBase := averaged_mem_on_determining_block S p (hSize p) G hGc hLog
      (hField₀ p) (fun l hl => (hChart p l hl).1) j hj.le
    have hMoved := averaged_mem_on_determining_block S p (hSize p) G hGc hLog
      (hField p) (fun l hl => (hChart p l hl).2.1) j hj.le
    exact ⟨blockTransport_mem_on_determining_block S t p hj (hSize p j hj) G hMean
      hBase (hChart p j hj).2.2.2.1 z hz w,
      blockTransport_mem_on_determining_block S t p hj (hSize p j hj) G hMean
        hMoved (hChart p j hj).2.2.2.2.1 z hz w⟩

/-- A uniform real logarithm radius makes the actual admissible
transformation of a real field group-valued, for either transport rule. -/
theorem admissibleTransformation_mem_on_group_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]),
      (∀ (p : BPt S) j, j < p.val.1 → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) →
      IsGField G U₀ → IsGField G W →
      (∀ p : BPt S, AdmissibleTransformationGroupChart S t U₀ W p r) →
      ∀ x : Fine[S], admissibleTransformation S t U₀ W x ∈ G.carrier := by
  obtain ⟨r, hr, hMean, hLog⟩ := G_radius G hGc
  exact ⟨r, hr, admissibleTransformation_mem_of_log_chart G hGc hMean hLog⟩

/-- The representative of the physical move of a gauge field by a real Lie
algebra form takes values in that gauge group throughout the real chart. -/
theorem admissibleTransformation_move_mem_on_group_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S]) (A : Forms[S]),
      (∀ (p : BPt S) j, j < p.val.1 → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) →
      IsGField G U₀ → (∀ μ z, A μ z ∈ G.lie) →
      (∀ p : BPt S, AdmissibleTransformationGroupChart S t U₀ (moveC U₀ (aC S • A)) p r) →
      ∀ x : Fine[S], admissibleTransformation S t U₀ (moveC U₀ (aC S • A)) x ∈ G.carrier := by
  obtain ⟨r, hr, hGroup⟩ := admissibleTransformation_mem_on_group_chart G hGc
  refine ⟨r, hr, ?_⟩
  intro S t U₀ A hSize hU₀ hA hChart x
  refine hGroup S t U₀ (moveC U₀ (aC S • A)) hSize hU₀ (fun μ z => ?_) hChart x
  exact G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hA μ z) (a0 S))) (hU₀ μ z)

private theorem block_expsG_le_of_chart (S : SeqDom) (p : BPt S) (j : ℕ) {r : ℝ}
    (hr : r ≤ 1 / 2048) {V : Config N (nn (hS S) S.mT S.k j)}
    (hChart : BlockTransportGroupChart S .mean p j r V)
    (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (x : Pts (hS S)) (i : Fin (nG (hS S) x)) :
    ‖expsG V (embedSite[S] j y) (hS S) x i‖ ≤ 1 / 1024 := by
  have hq := hChart y hy x i
  change ‖(1 / Complex.I : ℂ) •
    LogM (quotG V (embedSite[S] j y) (hS S) x i : Mat)‖ ≤ 1 / 1024
  simp only [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le (hq.trans (hr.trans (by norm_num)))).trans (by linarith)

/-- A real averaging chart supplies the group-valued mean transports and
their logarithm bounds throughout a determining block. -/
theorem retained_mean_transports_on_group_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (W : Cfg[S]) (p : BPt S), IsGField G W →
      (∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) →
      (∀ j < p.val.1, BlockAveragingGroupChart S p j r (averaged S W j)) →
      (∀ j < p.val.1, BlockTransportGroupChart S .mean p j r (averaged S W j)) →
      ∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
      ∀ x : Pts (hS S),
        blockTransport .mean (averaged S W j) (embedSite[S] j y) (hS S) x ∈ G.carrier ∧
          ∀ i, ‖expsG (averaged S W j) (embedSite[S] j y) (hS S) x i‖ ≤ 1 / 1024 := by
  obtain ⟨r₀, hr₀, hMean, hLog⟩ := G_radius G hGc
  let r := min r₀ (1 / 2048)
  refine ⟨r, lt_min hr₀ (by norm_num), ?_⟩
  intro S W p hW hSize hAverage hTransport j hj y hy x
  have hr : r ≤ r₀ := min_le_left _ _
  have hLog' : LogChartMem G r := by
    intro W hG hSmall
    exact hLog hG (hSmall.trans hr)
  have hMean' : MeanChartMem G r := fun hG hSmall => hMean hG (fun i => (hSmall i).trans hr)
  have hField := averaged_mem_on_determining_block S p hSize G hGc hLog'
    (fun μ z _ _ => hW μ z) hAverage j hj.le
  exact ⟨blockTransport_mem_on_determining_block S .mean p hj (hSize j hj) G hMean'
    hField (hTransport j hj) y hy x,
    block_expsG_le_of_chart S p j (min_le_right _ _) (hTransport j hj) y hy x⟩

/-- On a sufficiently small real group chart the physical axial and
admissibility equations have exactly one group-valued solution. -/
theorem existsUnique_real_admissibleTransformation_on_group_chart
    (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (t : TransportRule) (U₀ W : Cfg[S]),
      (∀ (p : BPt S) j, j < p.val.1 → 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) →
      IsGField G U₀ → IsGField G W →
      (∀ p : BPt S, AdmissibleTransformationGroupChart S t U₀ W p r) →
      ∃! u : Fine[S] → GLN, InAxialGauge S t U₀ (W.gauge u) ∧ Admissible S t U₀ u ∧
        ∀ x, u x ∈ G.carrier := by
  obtain ⟨r₀, hr₀, hMean₀, hLog₀⟩ := G_radius G hGc
  let r := min r₀ (1 / 2048)
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hr₂ : r ≤ 1 / 2048 := min_le_right _ _
  have hMean : MeanChartMem G r := by
    intro n inst V z h x hV hQ
    exact hMean₀ hV fun i => (hQ i).trans hr₁
  have hLog : LogChartMem G r := fun hW hSmall => hLog₀ hW (hSmall.trans hr₁)
  refine ⟨r, lt_min hr₀ (by norm_num), ?_⟩
  intro S t U₀ W hSize hU₀ hW hChart
  let u := admissibleTransformation S t U₀ W
  have hu : ∀ x, u x ∈ G.carrier :=
    admissibleTransformation_mem_of_log_chart G hGc hMean hLog S t U₀ W hSize hU₀ hW hChart
  have hDomain (v : Fine[S] → GLN) (hv : ∀ x, v x ∈ G.carrier) :
      AdmissibleTransformationDomain S t U₀ W v := by
    intro p j hj y hy
    cases t with
    | axial => exact ⟨trivial, trivial⟩
    | mean =>
      let F := admissibleFactorData S .mean U₀ W j
      let z := embedSite[S] j y
      have hz : levelPoint S j z ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hj.trans_le p.property.1)]
      have hF : F.2 z ∈ G.carrier :=
        (admissibleFactorData_mem_on_determining_block S .mean p (hSize p) G hGc hMean hLog
          (fun μ w _ _ => hU₀ μ w) (fun μ w _ _ => hW μ w) (hChart p) j hj.le).2 z hz
      refine ⟨⟨fun X => ?_, block_expsG_le_of_chart S p j hr₂ (hChart p j hj).2.2.2.2.1 y hy⟩,
        ⟨fun X => ?_, block_expsG_le_of_chart S p j hr₂ (hChart p j hj).2.2.2.2.2.1 y hy⟩⟩
      · rw [Function.comp_apply, SmallPlaquettes.norm_Ad_unitary G (hv _)]
        linarith [norm_nonneg X]
      · rw [SmallPlaquettes.norm_Ad_unitary G hF]
        linarith [norm_nonneg X]
  have hSpec := admissibleTransformation_spec S t U₀ W (hDomain u hu)
  exact ⟨u, ⟨hSpec.1, hSpec.2.1, hu⟩, fun v hv =>
    admissibleTransformation_unique S t U₀ W v ⟨hv.1, hv.2.1, hDomain v hv.2.2⟩⟩

end

end CoreLean.RetainedGauge
