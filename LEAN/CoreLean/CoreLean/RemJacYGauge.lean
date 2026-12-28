module

public import CoreLean.RemUnionCube
public import CoreLean.RemCentralGauge
public import CoreLean.RemJcGauge

@[expose] public section

/-! # The invariance of the Jacobian terms of a union

`lem:remainder-local`(ii), invariance of `J_c` and `J_b`, for a gauge transformation `u` with values in a connected `G`
(F601), at a quadruple `Φ = Quad.move U v` and its transform `Φ^u` both admissible on a set `Y_s` containing the sites
within `½Ma_n` of the point of the term, `w = u ∘ ups_n`:
* at a cube `□` with `Φ, Φ^u ∈ 𝔔(□, 0)`, `B'` at a bond of a box in `□̃¹` has its value in `𝔤^c` and is covariant
  (`central_Bprime_cube_gauge` at the central bonds, `restrictStarW_gauge` at the others; `box_Bprime_gauge`);
* `J_c`: the cube of the ball (`cube_of_ball`) has the box of `c` in `□̃¹` (`box_of_lbc_enl`), with the central bonds of
  the neighbours; `BondHyp` holds at `c` and the neighbours at `Mⁿ(Φ.U)` and `Mⁿ(Φ^u.U) = Mⁿ(Φ.U)^w`
  (`bondHyp_of_QSmall`, `Vq_gauge`), `CB̃` has values in `𝔤^c` on `B¹(c)` (`CmapW_mem_at`), and `‖CB̃‖_c < a₇`
  (`Bprime_central_small_bound`), so `JcW_gauge_G` applies (`jacC_Y_gauge`);
* `J_b`: the box of `b₋` lies in `□̃¹` (`box_sub_enl_succ`), `B'(b)` is covariant with value in `𝔤^c`
  (`box_Bprime_gauge`) and `detC` is invariant (`jac_inr_gauge`; `jacB_Y_gauge`).
* `box_Bprime_gauge`, `jacC_Y_gauge`, `jacB_Y_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`B'` at a bond of a box in `□̃¹`: in `𝔤^c` and covariant** under a gauge transformation with values in `G` which
keeps the quadruple in `𝔔(□, 0)`. -/
theorem box_Bprime_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (hG : G.LieInput)
      (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR),
      (toDomainsDirichlet _ hM hR hD).InD q → Quad.move U v ∈ 𝔔 q 0 → (Quad.move U v).gauge u ∈ 𝔔 q 0 →
      ∀ (yl : Site (nn (hS S) S.mT S.k n)), (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := (walkSeq S n mw hmw hC)) q 1 →
      ∀ (Bt : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, Bt ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
      ∀ (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k n)), z ∈ DeltaP yl (hS S) →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt ν z ∈ G.lieC ∧
      BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) Bt) ν z = Ad ((u ∘ SFCov.ups (hS S) S.mT S.k n) z) (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt ν z) := by
  obtain ⟨c, Cb, hc, hCb, HC⟩ := central_Bprime_cube_gauge G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG U v u hu cset bset hcO q hq hΦ hΦu yl hbox Bt
    hBt hBa ν z hzD
  by_cases hz : (ν, z) ∈ cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
  · obtain ⟨c₀, hc₀m, e⟩ := hz
    have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
    have hν : (cb (hS S) S.mT S.k n c₀).1 = ν := congrArg Prod.fst e
    have hz' : (cb (hS S) S.mT S.k n c₀).2 = z := congrArg Prod.snd e
    subst hν hz'
    have hx1 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩) ∈ enl (S := (walkSeq S n mw hmw hC)) q 1 :=
      hbox (Set.mem_biUnion hzD (cm_lbOf_mem hn (central_mem_bO S hn c₀ (hcO c₀ hc₀))))
    have hfe : ∀ c' (hc' : c' ∈ cO S n), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
        (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := (walkSeq S n mw hmw hC)) q 5 := by
      intro c' hc' hr
      rcases hr with e' | hb
      · subst e'
        exact CoreLean.WalkFamilies.enl_mono q (by norm_num) hx1
      · have h2 := box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) (r := 1) (by omega) hq
          ⟨c₀, hcO c₀ hc₀⟩ hx1
        exact CoreLean.WalkFamilies.enl_mono q (by norm_num) (h2 (bond_mem_boxR hn hb (central_mem_bO S hn c' hc')))
    exact HC S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 hG U v u hu cset bset hcO c₀ hc₀ q hq
      hΦ hΦu hfe Bt hBt hBa
  · refine ⟨BprimeW_mem_not_central hG cset bset _ hBt hz, ?_⟩
    rw [BprimeW_apply_not_central cset bset rM _ _ hz, restrictStarW_gauge, BprimeW_apply_not_central cset bset rM _ _ hz]
    rfl

/-- **`J_c` of a union is invariant** under a gauge transformation with values in a connected `G` which keeps the
quadruple admissible on `Y_s`. -/
theorem jacC_Y_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset)
        (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef y) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → y ∈ Ys) →
      Admissible hD RW 𝔔 Ys (Quad.move U v) → Admissible hD RW 𝔔 Ys ((Quad.move U v).gauge u) →
      ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ < a7 (hS S) rM →
      JcW hG cset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) (CmapW cset bset (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) ((g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)) c₀ =
        JcW hG cset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A)) c₀ := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₂, Cb, hc₂, hCb, hBd⟩ := Bprime_central_small_bound G hGc hN h h28 rM hrM
  obtain ⟨c₃, hc₃, HB⟩ := bondHyp_of_QSmall G hGc hN h hh rM hrM
  obtain ⟨rl, hrl, -, hL⟩ := log_mem_lie G hGc
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ rl →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW hWr =>
    (hL W hW rl hWr le_rfl).1
  refine ⟨min c₂ c₃, Cb, lt_min hc₂ hc₃, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v u hu cset bset hcO c₀ hc₀ Ys hYs hadm
    hadmu g A hA hAs
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z => (G.lieCSubmodule hG).smul_mem _ (hA ν z)
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbc hn ⟨c₀, hcO c₀ hc₀⟩)
    (fromBO_lbOf hn _) Ys hYs
  have hΦ : Quad.move U v ∈ 𝔔 q 0 := hadm q 0 hq (Nat.zero_le _) h9
  have hΦu : (Quad.move U v).gauge u ∈ 𝔔 q 0 := hadmu q 0 hq (Nat.zero_le _) h9
  have hbox := box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) (r := 0) (by omega) hq ⟨c₀, hcO c₀ hc₀⟩ hx0
  have hloc : ∀ c' (hc' : c' ∈ cset), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hcO c' hc'⟩) ∈ enl (S := (walkSeq S n mw hmw hC)) q 1 := by
    intro c' hc' hr
    rcases hr with e' | hb
    · subst e'
      exact CoreLean.WalkFamilies.enl_mono q (by norm_num) hx0
    · exact hbox (bond_mem_boxR hn hb (central_mem_bO S hn c' (hcO c' hc')))
  have hQ3 : ∀ Ψ ∈ 𝔔 q 0, Ψ ∈ QSmall G c₃ 9 q := fun Ψ hΨ => qSmall_mono_c (min_le_right _ _) (h𝔔 q hΨ)
  have hH : ∀ Ψ ∈ 𝔔 q 0, ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (w : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A' : Form1 N (nn (hS S) S.mT S.k n)),
        BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (Vq (hS S) S.mT S.k Ψ.U n) w A' :=
    fun Ψ hΨ c' hc' hr => HB S hSh hn mw hmw hC hD hlev hR2 hRM hML (r := 1) (by norm_num) (by omega) q hq Ψ
      (hQ3 Ψ hΨ) ⟨c', hcO c' hc'⟩ (hloc c' hc' hr)
  -- the smallness of `CB̃` at `c₀`
  have hsm : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (Q : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (U0 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (B : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c₂ ∧
        SmallWith G (walkSeq S n mw hmw hC) n Q U0 B α α₁ ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (Quad.move U v).U μ x = AverageHolo.moveC U0 B μ x) ∧
        (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q := by
    intro c' hc' hr
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox'⟩ := bond_small_of_admissible G S hn mw hmw hC hD hlev
      hR2 hRM hML (r := 1) (by norm_num) (by omega) q hq (Quad.move U v)
      (qSmall_mono_c (min_le_left _ _) (h𝔔 q hΦ)) ⟨c', hcO c' hc'⟩ (hloc c' hc' hr)
    exact ⟨_, U0, B, α, α₁, hα, hα₁, hαc, hSW, hUB0, hbox'⟩
  have hCs := ((hBd (walkSeq S n mw hmw hC) hSh hlev hn (Quad.move U v).U cset bset hc₀ hsm ((g : ℂ) • A)).1).trans_lt hAs
  obtain ⟨w₁, A₁, H₁⟩ := hH _ hΦ c₀ hc₀ (Or.inl rfl)
  obtain ⟨w₂, A₂, H₂⟩ := hH _ hΦu c₀ hc₀ (Or.inl rfl)
  have hCm : ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 ν z →
      CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z hb =>
    CmapW_mem_at hG hGc hrl hLog hrM hn cset bset _ hgA ν z fun c' hc' he =>
      hH _ hΦ c' hc' (Or.inr (by rw [he]; exact hb))
  have hV : (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) = (Vq (hS S) S.mT S.k (Quad.move U v).U n).gauge (u ∘ SFCov.ups (hS S) S.mT S.k n) := Vq_gauge (hS S) S.mT S.k (Quad.move U v).U u hn.le
  rw [hV] at H₂ ⊢
  rw [← CoreLean.RetainedUnit.AdF_smul_form, CmapW_gauge cset bset hn4]
  exact JcW_gauge_G hG hGc hrl hLog hrM hn4 cset _ (fun z => hu _)
    (fun z => AverageHolo.carrier_le_complexified G hGc hconn (hu _)) _ hc₀ H₁ H₂ hCs hCm

/-- **`J_b` of a union is invariant** under a gauge transformation with values in a connected `G` which keeps the
quadruple admissible on `Y_s`. -/
theorem jacB_Y_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (b : Fin 4 × FineL (hS S) S.mT S.k n) (hbO : b ∈ bO S n)
        (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef y) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b hbO))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → y ∈ Ys) →
      Admissible hD RW 𝔔 Ys (Quad.move U v) → Admissible hD RW 𝔔 Ys ((Quad.move U v).gauge u) →
      ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n) ((g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) b.1 b.2)) =
        Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) b.1 b.2)) := by
  obtain ⟨c, Cb, hc, hCb, HB⟩ := box_Bprime_gauge G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v u hu cset bset hcO b hbO Ys hYs hadm
    hadmu g A hA hAs
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z => (G.lieCSubmodule hG).smul_mem _ (hA ν z)
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn b hbO)
    (fromBO_lbOf hn hbO) Ys hYs
  have hself : b.2 ∈ DeltaP b.2 (hS S) := by
    show Blocks.dinf b.2 b.2 ≤ 3 * hS S + 1
    rw [RetainedUnit.dinf_self_zero]
    omega
  have hbox := box_sub_enl_succ (walkSeq S n mw hmw hC) hn.le hqn (three_L_le S hML) b.2 hself (cm_lbOf_mem hn hbO) hx0
  obtain ⟨hm, hcov⟩ := HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 hG U v u hu cset bset hcO q hq
    (hadm q 0 hq (Nat.zero_le _) h9) (hadmu q 0 hq (Nat.zero_le _) h9) b.2 hbox ((g : ℂ) • A) hgA hAs b.1 b.2 hself
  rw [← CoreLean.RetainedUnit.AdF_smul_form, hcov]
  exact congrArg Complex.log
    (detC_Ad hG (AverageHolo.carrier_le_complexified G hGc hconn (hu (SFCov.ups (hS S) S.mT S.k n b.2))) hm)

end WalkFamilies
end CoreLean
