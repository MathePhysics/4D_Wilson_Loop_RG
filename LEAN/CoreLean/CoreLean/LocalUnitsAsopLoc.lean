module

public import CoreLean.LocalUnitsLoc

@[expose] public section

/-! # `lem:local-units`(iii): the locality of `Δ(𝐔) + DD^* + Q^*𝖺Q` at a bond

At a bond `(x, μ)` the operator `Asop = Δ(𝐔) + D_𝐔D^*_𝐔 + Q^*𝖺Q` reads the links at the bonds starting within
`|·|_∞ ≤ 2` of `x` (`Δ(𝐔) = D^*_𝐔D_𝐔 + Δ'(𝐔)`, `hessOp'_local`, and `D_𝐔D^*_𝐔`) and the averages `Q` at the layer bonds
whose box contains `(x, μ)` (`Q^*𝖺Q`: `qseqStar_zero_of`, `QseqStar_congr_of`). Near the centre of `□` these lie in
`□̃⁹` (`Qseq_local_near`, `layer_center_near_of_box`), and so `K(h_□) = [h_□, Asop]` reads `𝐔` on `□̃⁹` at the bonds
near the centre (`retainedVectorCommutator_congr_near`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "QQ" => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat))
local notation "QS" => SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat))

/-- **`Δ(𝐔)A(x, μ)` reads the links at the bonds starting within `|·|_∞ ≤ 2` of `x`.** -/
lemma hessOp_congr_at {G : GaugeGroup N} (hG : G.LieInput) (U U' : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hU2 : ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z) :
    hessOp (PairConcrete.aC S) hG U A μ x = hessOp (PairConcrete.aC S) hG U' A μ x := by
  have h0 : Blocks.dinf x x ≤ 2 := by rw [dinf_self'']; omega
  have h1 : ∀ ν, Blocks.dinf (x - unit _ ν) x ≤ 2 := fun ν => by
    have h := dinf_add_unit (x - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    omega
  have hP : hessOp' (PairConcrete.aC S) hG U A μ x = hessOp' (PairConcrete.aC S) hG U' A μ x := by
    refine hessOp'_local (PairConcrete.aC S) hG (PairConcrete.aC_ne S) U U' A A μ x (fun i k y _ hc => ?_)
      (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
    obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hc
    exact ⟨hU2 i y (hy.trans (by decide)), hU2 k _ hi, hU2 i _ hk, hU2 k y (hy.trans (by decide))⟩
  have hDD : Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) μ x =
      Ds2 (PairConcrete.aC S) U' (D1 (PairConcrete.aC S) U' A) μ x := by
    show (∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) U ν (D1 (PairConcrete.aC S) U A ν μ) x else 0) =
      ∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) U' ν (D1 (PairConcrete.aC S) U' A ν μ) x else 0
    refine Finset.sum_congr rfl fun ν _ => ?_
    have e1 := hU2 ν x h0
    have e2 := hU2 μ x h0
    have e3 := hU2 ν (x - unit _ ν) (h1 ν)
    have e4 := hU2 μ (x - unit _ ν) (h1 ν)
    simp only [Dbw, D1, Dfw, Config.val, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4]
  show (Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U A) + hessOp' (PairConcrete.aC S) hG U A) μ x =
    (Ds2 (PairConcrete.aC S) U' (D1 (PairConcrete.aC S) U' A) + hessOp' (PairConcrete.aC S) hG U' A) μ x
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hDD, hP]

omit [NeZero N] in
/-- **`D_𝐔D^*_𝐔A(x, μ)` reads the links at the bonds starting within `|·|_∞ ≤ 2` of `x`.** -/
lemma D0Ds1_congr_at (U U' : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hU2 : ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z) :
    D0L (PairConcrete.aC S) U (Ds1L (PairConcrete.aC S) U A) μ x =
      D0L (PairConcrete.aC S) U' (Ds1L (PairConcrete.aC S) U' A) μ x := by
  have h0 : Blocks.dinf x x ≤ 2 := by rw [dinf_self'']; omega
  have hm : ∀ ν, U ν (x - unit _ ν) = U' ν (x - unit _ ν) := fun ν => hU2 ν _ (by
    have h := dinf_add_unit (x - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    omega)
  have hp : ∀ ν, U ν (x + unit _ μ - unit _ ν) = U' ν (x + unit _ μ - unit _ ν) := fun ν => hU2 ν _ (by
    have h := dinf_add_unit (x + unit _ μ - unit _ ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    have h' := dinf_add_unit x μ
    have ht := Blocks.dinf_triangle (x + unit _ μ - unit _ ν) (x + unit _ μ) x
    omega)
  have e := hU2 μ x h0
  show Dfw (PairConcrete.aC S) U μ (Ds1 (PairConcrete.aC S) U A) x =
    Dfw (PairConcrete.aC S) U' μ (Ds1 (PairConcrete.aC S) U' A) x
  simp only [Dfw, Ds1, Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, e, hm, hp]

open Classical in
/-- **`Q^*𝖺QA(x, μ)` reads `Q` at the layer bonds whose box contains `(x, μ)`.** -/
lemma constraintOp_congr_at (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S)) (aa : ℂ) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      ∀ B : Form1 N (SequenceAverages.N0 S), QQ U B c = QQ U' B c) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A μ x =
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U' aa A μ x := by
  let w : SequenceIndex.LBond S → ℂ := fun c => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹
  let box : SequenceIndex.LBond S → Prop := fun c => (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2
  let ν : SequenceIndex.LBond S → Mat := ConcretePairing.mulW w (QQ U A)
  let ν' : SequenceIndex.LBond S → Mat := ConcretePairing.mulW w (QQ U' A)
  let νr : SequenceIndex.LBond S → Mat := fun c => if box c then w c • QQ U A c else 0
  -- the data outside the boxes through the bond do not contribute
  have hcut : ∀ (V : Config N (SequenceAverages.N0 S)) (ρ : SequenceIndex.LBond S → Mat),
      (∀ c, box c → ρ c = νr c) → QS V ρ μ x = QS V νr μ x := by
    intro V ρ hρ
    have h0 := qseqStar_zero_of hnn V (ρ - νr) μ x (fun c hc => by
      rw [Pi.sub_apply, hρ c hc, sub_self])
    rw [map_sub] at h0
    exact sub_eq_zero.1 h0
  have hr : ∀ c, box c → ν c = νr c := fun c hc => by
    show w c • QQ U A c = (if box c then w c • QQ U A c else 0)
    rw [if_pos hc]
  have hr' : ∀ c, box c → ν' c = νr c := fun c hc => by
    show w c • QQ U' A c = (if box c then w c • QQ U A c else 0)
    rw [if_pos hc, hQ c hc A]
  have hcongr : QS U νr = QS U' νr := QseqStar_congr_of νr fun c hc => by
    have hb : box c := by
      by_contra hb
      apply hc
      show (if box c then w c • QQ U A c else 0) = 0
      rw [if_neg hb]
    exact hQ c hb
  show QS U ν μ x = QS U' ν' μ x
  rw [hcut U ν hr, hcut U' ν' hr', hcongr]

/-- **`Asop = Δ(𝐔) + D_𝐔D^*_𝐔 + Q^*Q` at a bond** reads the links near the bond and `Q` at the boxes through it. -/
lemma Asop_congr_at {G : GaugeGroup N} (hG : G.LieInput)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hU2 : ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z)
    (hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      ∀ B : Form1 N (SequenceAverages.N0 S), QQ U B c = QQ U' B c) :
    WalkLocal.Asop S hG U A μ x = WalkLocal.Asop S hG U' A μ x := by
  show (hessOp (PairConcrete.aC S) hG U A + D0L (PairConcrete.aC S) U (Ds1L (PairConcrete.aC S) U A) +
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) A) μ x =
    (hessOp (PairConcrete.aC S) hG U' A + D0L (PairConcrete.aC S) U' (Ds1L (PairConcrete.aC S) U' A) +
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U' ((1 : ℝ) : ℂ) A) μ x
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, hessOp_congr_at hG U U' A μ x hU2, D0Ds1_congr_at U U' A μ x hU2,
    constraintOp_congr_at hnn U U' _ A μ x hQ]

/-- **`K(h) = [h, Asop]` at a bond** reads the links near the bond and `Q` at the boxes through it. -/
lemma vcomm_congr_at {G : GaugeGroup N} (hG : G.LieInput)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hU2 : ∀ κ z, Blocks.dinf z x ≤ 2 → U κ z = U' κ z)
    (hQ : ∀ c : SequenceIndex.LBond S, (x, μ) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 →
      ∀ B : Form1 N (SequenceAverages.N0 S), QQ U B c = QQ U' B c) :
    retainedVectorCommutator hG U h A μ x = retainedVectorCommutator hG U' h A μ x := by
  show ((h x : ℝ) : ℂ) • WalkLocal.Asop S hG U A μ x - WalkLocal.Asop S hG U (HL h A) μ x =
    ((h x : ℝ) : ℂ) • WalkLocal.Asop S hG U' A μ x - WalkLocal.Asop S hG U' (HL h A) μ x
  rw [Asop_congr_at hG hnn U U' A μ x hU2 hQ, Asop_congr_at hG hnn U U' (HL h A) μ x hU2 hQ]

end WalkFamilies
end CoreLean

end
