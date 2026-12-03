import CoreLean.BlockFormBumpAssembly
import CoreLean.SFAssemblyDir

/-! The concrete Dirichlet lower bound at a real small field. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing SFBounds SFCov
  CompressedInverse PairConcrete SequenceSymmetry SFBox SFBox.SeqDomBox RelativeAverage BlockHolonomies

variable (S : SeqDom) {N : ℕ} [NeZero N] (G : GaugeGroup N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 4000000 in
-- The three compressed operator instances are identified with the pair data.
/-- The Dirichlet block bound at a real small field, with the compressed
operators and block transports supplied by the small-field theorems. -/
theorem block_form_dirichlet_small_field_uniform (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ m₀ : ℕ, ∃ αmax : ℝ, 0 < αmax ∧
      ∀ (S : SeqDom), S.L = L → ∀ (_ : m₀ ≤ S.mM), 21 * S.L ≤ S.R →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) {α : ℝ}, RegField S X α →
        0 ≤ α → α ≤ αmax → (∀ i x, X i x ∈ G.lie) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
            (∀ j ≤ S.k, PlaqBoundHS (cfgX X) ((S.toDomSeq).Ω j)
              (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
            ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
              let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), cfgX X, 0, 1, S.ef ⁻¹' ΩD⟩
              let v := extendLayerData S μ
              let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
              (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
                (pairLB S N v (Qseq S d.inN d.log d.U
                  (GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) (QseqStar S d.inN d.log d.U v)))).re := by
  have hN := NeZero.pos N
  obtain ⟨m₀, _, c₀, hc₀, hunit⟩ := ops_exist_sfD G hGc hG hN hconn L hL₀
  obtain ⟨mp, _, cp, hcp, hpos⟩ := DeltaA_Gs_pos_sfD G hGc hG hN hconn L hL₀
  obtain ⟨cw, hcw, htransport⟩ := Wf_unitary ((L - 1) / 2) (by omega) G hGc hN
  let αmax := min (min c₀ cp) (cw / ((L : ℝ) + 1))
  refine ⟨max m₀ mp, αmax, lt_min (lt_min hc₀ hcp) (by positivity), ?_⟩
  intro S hSL hm hR hRM hn X α hX hα hαmax hXr ΩD hD
  subst L
  let D : Set (Site (SequenceAverages.N0 S)) := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), cfgX X, 0, 1, D⟩
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * S.L ≤ _)
  have hwide : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S D := by
    intro x hx
    have ha : 0 ≤ 2 * sp S.L S.k 1 := mul_nonneg (by norm_num) (SeqDom.sp_pos S.Lpos _).le
    refine ⟨hD _ hx _ (by rw [dist_self]; exact ha), fun i => ?_⟩
    apply hD _ hx
    rw [ef_add_unit S x i, dist_comm]
    have hs : sp S.L S.k 0 ≤ sp S.L S.k 1 := S.sp_mono (by omega)
    exact (S.dist_bend 0 (S.ef x) i).trans (by linarith [SeqDom.sp_pos (k := S.k) S.Lpos 1])
  have hXc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) := GaugeGroup.lie_subset_lieC (hXr i x)
  have hU : LatticeKappa.IsGField G d.U := fun i x => exp_mem_of_lie G (hXr i x)
  obtain ⟨hK0, hKM, hKG⟩ := hunit S rfl ((le_max_left _ _).trans hm) hR X α hX hα
    (hαmax.trans ((min_le_left _ _).trans (min_le_left _ _))) hXc D hwide
  have hP : ∀ f, piF1 hG d.ΩD f = f → (∀ i x, f i x ∈ G.lie) →
      0 ≤ (pairForm1 (aC S) f (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) f)).re := by
    intro f hf hfR
    by_cases hf0 : f = 0
    · simp [hf0]
    have h := hpos S rfl ((le_max_right _ _).trans hm) hR X α hX hα
      (hαmax.trans ((min_le_left _ _).trans (min_le_right _ _))) hXc D hwide hXr f hfR hf hf0
    rw [pairForm1_symm]
    exact h.1.2.le
  have hαw : α * S.L < cw := by
    have ha : α ≤ cw / ((S.L : ℝ) + 1) := hαmax.trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right ha hL.le).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hcw]
  have hW := htransport S rfl hRMS hn hX hα hXr hαw
  exact block_form_dirichlet_from_real_operators S hG d hGc rfl rfl rfl hD hRM hn hU le_rfl
    hK0 hKM hKG hP (fun y _ x _ => hW y x)

open SFCov in
open scoped Matrix.Norms.L2Operator in
theorem block_form_dirichlet_small_field (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m₀ : ℕ, ∃ αmax : ℝ, 0 < αmax ∧
      ∀ (_ : m₀ ≤ S.mM), 21 * S.L ≤ S.R →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) {α : ℝ}, RegField S X α →
        0 ≤ α → α ≤ αmax → (∀ i x, X i x ∈ G.lie) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
            (∀ j ≤ S.k, PlaqBoundHS (cfgX X) ((S.toDomSeq).Ω j)
              (εp * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) →
            ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
              let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), cfgX X, 0, 1, S.ef ⁻¹' ΩD⟩
              let v := extendLayerData S μ
              let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
              (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
                (pairLB S N v (Qseq S d.inN d.log d.U
                  (GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) (QseqStar S d.inN d.log d.U v)))).re := by
  obtain ⟨m, a, ha, H⟩ := block_form_dirichlet_small_field_uniform G hGc hG hconn S.L S.three_le_L
  exact ⟨m, a, ha, H S rfl⟩

open SFCov in
open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 5500000 in
-- Transporting the layer data and both fine operators uses dependent bond indices.
/-- The Dirichlet block lower bound at a group-valued gauge transform of the
trivial connection, with the same constant as at the trivial connection. -/
theorem block_form_dirichlet_trivial_gauge_uniform (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ m₀ : ℕ,
      ∀ (S : SeqDom), S.L = L → m₀ ≤ S.mM → 21 * S.L ≤ S.R → 4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))),
        (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
        ∀ (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
          ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
            let U := (RelativeAverage.oneC (N := N)).gauge u
            let D := S.ef ⁻¹' ΩD
            let v := extendLayerData S μ
            let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
            (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
              (pairLB S N v (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U
                (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
                  (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U v)))).re := by
  have hN := NeZero.pos N
  obtain ⟨mb, αmax, hαmax, hbound⟩ := block_form_dirichlet_small_field_uniform G hGc hG hconn L hL₀
  obtain ⟨mg, _, ag, hag, hcov⟩ := cov1_sfD G hGc hG hN hconn L hL₀
  obtain ⟨cq, hcq, hgood⟩ := QGood1_torus ((L - 1) / 2) (by omega) G hGc hN
  refine ⟨max mb mg, ?_⟩
  intro S hSL hm hR hRM hn ΩD hD u hu μ hμ
  subst L
  let X : Form1 N (SequenceAverages.N0 S) := 0
  let V := cfgX X
  let U := V.gauge u
  let D := S.ef ⁻¹' ΩD
  have hV : V = (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) := by
    funext i x
    simp [V, X, cfgX, RelativeAverage.oneC]
  have hX : RegField S X 0 := by constructor <;> intros <;> simp [X]
  have hXr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : X i x ∈ G.lie := G.zero_mem_lie
  have hXc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) := GaugeGroup.lie_subset_lieC (hXr i x)
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * S.L ≤ _)
  have huG (x : Site (SequenceAverages.N0 S)) : u x ∈ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn (hu x)
  have huv (x : Site (SequenceAverages.N0 S)) (Z : Mat) : ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    linarith [norm_nonneg Z]
  obtain ⟨hGcova, _⟩ := hcov S rfl ((le_max_right _ _).trans hm) hR X 0 hX le_rfl hag.le
    hXc u huG huv 1 D (aC_ne S)
  have hQgood := hgood S rfl hRMS hn hX le_rfl (by simpa using hcq.le)
  have huC (c : LBond S) : uC S u c ∈ G.carrier := hu _
  let μ₀ (c : retainedLayerBonds S ΩD) := Ad (uC S u c.val)⁻¹ (μ c)
  have hμ₀ (c : retainedLayerBonds S ΩD) : μ₀ c ∈ G.lie :=
    GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (huC c.val)) (hμ c)
  let v₀ := extendLayerData S μ₀
  let v := extendLayerData S μ
  have hv : (fun c => Ad (uC S u c) (v₀ c)) = v := by
    classical
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · simp only [v₀, v, extendLayerData, dite_eq_left hc, μ₀, ← Ad_mul, mul_inv_cancel]
      simp [Ad]
    · simp [v₀, v, extendLayerData, hc, Ad]
  have hmData : (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) =
      ∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ₀ c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold μ₀
    rw [hs2_Ad_unitary (G.unitary _ (G.carrier.inv_mem (huC c.val)))]
  let Q (W : Config N (SequenceAverages.N0 S)) := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) W
  let Qs (W : Config N (SequenceAverages.N0 S)) := QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) W
  let Gd (W : Config N (SequenceAverages.N0 S)) := GsD S hG (fun _ => True)
    (fun W => LogM (W : Mat)) W 1 D (aC_ne S)
  have hQs : Qs U v = AdF1 u (Qs V v₀) := by
    rw [← hv]
    exact QseqStar_gauge_loc S V u huv hn hQgood v₀
  have hq : Q U (Gd U (Qs U v)) = fun c => Ad (uC S u c) (Q V (Gd V (Qs V v₀)) c) := by
    rw [hQs, show Gd U (AdF1 u (Qs V v₀)) = AdF1 u (Gd V (Qs V v₀)) from hGcova _]
    funext c
    exact Qseq_gauge_loc S V u huv hn hQgood (Gd V (Qs V v₀)) c
  have hpair : pairLB S N v (Q U (Gd U (Qs U v))) = pairLB S N v₀ (Q V (Gd V (Qs V v₀))) := by
    rw [hq, ← hv]
    simp only [SequenceIndex.pairLB, CriticalConcrete.pairF]
    rw [SFCov.wpair_Ad]
  obtain ⟨δ, hδ, hb⟩ := hbound S rfl ((le_max_left _ _).trans hm) hR hRM hn X hX le_rfl hαmax.le hXr ΩD hD
  have hP : ∀ j ≤ S.k, PlaqBoundHS V ((S.toDomSeq).Ω j) 0 := by
    intro j hj i t x hx
    rw [hV, LevelsBridge.plaq_oneC, Units.val_one, sub_self, RegularAverages.hs_zero']
  have hsmall := hb (εp := 0) le_rfl hδ.le (by simpa using hP) μ₀ hμ₀
  change (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ₀ c)) /
      (4 * ((2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2)) ≤
    (pairLB S N v₀ (Q V (Gd V (Qs V v₀)))).re at hsmall
  dsimp only
  rw [← hV, hmData]
  change _ ≤ (pairLB S N v (Q U (Gd U (Qs U v)))).re
  simpa only [hpair] using hsmall

open SFCov in
open scoped Matrix.Norms.L2Operator in
theorem block_form_dirichlet_trivial_gauge (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m₀ : ℕ,
      m₀ ≤ S.mM → 21 * S.L ≤ S.R → 4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))),
        (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
        ∀ (u : Fine → Matˣ), (∀ x, u x ∈ G.carrier) →
          ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
            let U := (RelativeAverage.oneC (N := N)).gauge u
            let D := S.ef ⁻¹' ΩD
            let v := extendLayerData S μ
            let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
            (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
              (pairLB S N v (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U
                (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
                  (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U v)))).re := by
  obtain ⟨m, H⟩ := block_form_dirichlet_trivial_gauge_uniform G hGc hG hconn S.L S.three_le_L
  exact ⟨m, H S rfl⟩

end LayerBump
end BlockFormDirichlet
end CoreLean
