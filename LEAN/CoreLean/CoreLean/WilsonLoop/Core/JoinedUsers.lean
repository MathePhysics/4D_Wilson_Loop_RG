module

public import CoreLean.WilsonLoop.Core.CollectedSum
public import CoreLean.WilsonLoop.Core.JoinedDefined
public import CoreLean.WilsonLoop.Core.RPartLink

@[expose] public section

/-!
# The uses of the definedness at the joined pairs

The property `RTermFamily.IsDefinedOnJoined` of the families of `𝐑`-terms (Core, `prop:chain-membership`(ii)) gives the hypotheses on the domains which the other
parts of the proof ask for.

* `JoinedToReal.restrict_set`: the restriction of a joined pair to a smaller set at the same scale.
* `RTermFamily.IsDefinedOnJoined.mem_pairSet`: the hypothesis of `prop:r-potentials` on a term, for a label in whose domain `Ω_j` the set of the term is interior.
* `RTermFamily.IsDefinedOnJoined.deep`: the hypothesis of `thm:collected-step`, `RTermFamily.IsDefinedOnDeep`.
-/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

section

variable {S : SeqDom} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)}

/-- **The restriction of a joined pair to a smaller set** at the same scale, with the same label. -/
theorem JoinedToReal.restrict_set (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) {s : PairSize} {p : PairData S N × BaseForms N S} (hsep : p.1.IsSeparated)
    (h : JoinedToReal G (formedSet Q ρ 𝓡 s) p) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ p.1.X) :
    JoinedToReal G (formedSet Q ρ 𝓡 s) (p.1.restrict p.1.j p.1.Ω X, p.2) := by
  refine h.restrict hX fun p' hp' e1 e2 e3 _ => ?_
  obtain ⟨⟨r, tw, R, hF, hB⟩, hE⟩ := hp'
  rw [← e1, ← e2]
  rw [← e3] at hX
  have h0 : p'.1.Ω 0 = Set.univ := e2 ▸ hsep.zero
  have hanti : ∀ i < p'.1.j, p'.1.Ω (i + 1) ⊆ p'.1.Ω i := by rw [e1, e2]; exact hsep.anti
  have hb : IsBelow p'.1 p'.1.j p'.1.Ω X := ⟨le_rfl, h0, hanti, fun _ _ => subset_rfl, hX⟩
  have hs : lowerSize p'.1.j p'.1.j s = s := ite_eq_right (lt_irrefl _)
  have key : ∀ {Ub : Config N (SequenceAverages.N0 S)} {J A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
      {ψ : Form0 N (SequenceAverages.N0 S)} {q : Form1 N (SequenceAverages.N0 S)},
      ExplicitConditions S G Q.βd p'.1.Ω p'.1.j p'.1.X (ρ.factor s p'.1.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J p'.1.U A' K ψ q →
        ExplicitConditions S G Q.βd p'.1.Ω p'.1.j X (ρ.factor s p'.1.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J p'.1.U A' K ψ q := fun hq => by
    have h1 := hq.restrict_scale hL Q.βd_pos.le hρ le_rfl h0 hanti (fun _ _ => subset_rfl) hX
    rwa [hs] at h1
  obtain ⟨hg, A', K, ψ, q, hq⟩ := hF.explicit
  obtain ⟨K', ψ', q', hq'⟩ := hF.base
  have hB' : r.HasBaseForm Q.βd ρ s hG (p'.1.restrict p'.1.j p'.1.Ω X, p'.2) := by
    have h1 : r.HasBaseForm Q.βd ρ (lowerSize p'.1.j p'.1.j s) hG (p'.1.restrict p'.1.j p'.1.Ω X, p'.2) := hB.scale (p' := (p'.1.restrict p'.1.j p'.1.Ω X, p'.2)) Q.βd_pos.le hL hρ h0 hanti le_rfl (fun _ _ => subset_rfl) hX rfl rfl rfl
    rwa [hs] at h1
  exact ⟨⟨r, tw, _, ⟨hF.formed.restrict hb, ⟨⟨fun i hi B hB => (hg.box_class i hi B hB).mono fun z hz => ⟨hz.1, hX hz.2⟩,
    fun B hB hB' => (hg.box_top B hB hB').mono fun z hz => ⟨hz.1, hX hz.2⟩⟩, A', K, ψ, q, key hq⟩, K', ψ', q', key hq'⟩, hB'⟩, key hE⟩

/-- **The hypothesis of `prop:r-potentials` on the domain of a term** `(j, X)`: it contains the joined pairs on `X^{∼3}` for a label in whose domain `Ω_j` this set is
interior. -/
theorem RTermFamily.IsDefinedOnJoined.mem_pairSet {n : ℕ} {hn : n ≤ S.k} {i : FinerIdx hn} {R : RTermFamily N (FinerIdx.grid hn i.1)} {r : CubeGrid (SequenceAverages.N0 S)}
    (h : R.IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn) r Q ρ 𝓡) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L)
    {𝔘 : (X : Finset (FinerIdx.grid hn i.1).Idx) → Set (PairOn N (R.sites X))} {r' : CubeGrid (SequenceAverages.N0 S)} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r' ϱ κ)
    (hX : i.2 ∈ Cubes.domains (FinerIdx.grid hn i.1).num) {Ω : ℕ → Set (Tor (ellT S.L S.mT))} (h0 : Ω 0 = Set.univ)
    (hsep : ∀ l < (i.1 : ℕ), ∀ y ∈ Ω (l + 1), ∀ z, dist y z ≤ 3 * sp S.L S.k (l + 1) → z ∈ Ω l)
    (hint : ∀ x ∈ i.dom, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k i.1) → z ∈ Ω i.1) (P : PairData S N) (F : BaseForms N S)
    (hP : JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F)) (hj : P.j = i.1) (hΩ : P.Ω = Ω) (hPX : P.X = i.dom) : (P.Ub, P.J) ∈ R.pairSet i.2 := by
  obtain ⟨j, Ω', X, Ub, J, U⟩ := P
  obtain rfl : j = i.1 := hj
  obtain rfl : Ω' = Ω := hΩ
  obtain rfl : X = i.dom := hPX
  have hY : gset S i.1 (Cubes.enlargeIter R.width i.2) ⊆ i.dom := gset_mono (Cubes.enlargeIter_mono_left (by rcases hR.width_eq with h | h <;> omega) _)
  exact (h i.2 (Cubes.mem_domains.1 hX) _ F (hP.restrict_set hL hρ ⟨h0, hsep⟩ hY) (fun x hx z hz => hint x (hY hx) z hz) ⟨h0, hsep⟩ rfl rfl).mem

end

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {Rr : ℕ} [NeZero Rr]

/-- **The hypothesis of `thm:collected-step` on the domains** follows from the definedness at the joined pairs. -/
theorem RTermFamily.IsDefinedOnJoined.deep (D : DomainSeq C.toScales C.eM C.eM_le_mT Rr) {Q : PairSetting hG D.toSeqDom} {ρ : StepRadii}
    {𝓡 : Set (Root D.toSeqDom N)} {m : ℕ} (hk : m + 1 ≤ C.k) {R : RTermFamily N (C.pi (m + 1) hk)} {r : CubeGrid (SequenceAverages.N0 D.toSeqDom)}
    {s : PairSize} (h : (R.castGrid D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Q ρ 𝓡 s) : R.IsDefinedOnDeep D Q ρ 𝓡 s := by
  intro X hX P F hJ hint hsep hj hPX
  have hw := R.castGrid_width D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl
  have hX' : P.X = gset D.toSeqDom (m + 1) (Cubes.enlargeIter (R.castGrid D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl).width X) := by
    rw [hw]
    exact hPX.trans (gset_eq_toTorus D hk (Cubes.enlargeIter R.width X)).symm
  have h1 := (h X hX P F hJ hint hsep hj hX').mem
  have h2 := ((RTermFamily.castGrid_spec R D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl (X := X) (X' := X) fun x =>
    iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid D hk x))).1 (fun μ x => P.Ub μ (x.cast D.size_eq_N0)) (fun μ x => P.J μ (x.cast D.size_eq_N0))).1
  refine h2.1 ?_
  have e1 : Config.cast D.size_eq_N0 (fun μ x => P.Ub μ (x.cast D.size_eq_N0)) = P.Ub := funext fun μ => funext fun x => by
    have hx := Site.cast_cast_symm D.size_eq_N0 x
    exact (congrArg (Config.cast D.size_eq_N0 (fun μ x => P.Ub μ (x.cast D.size_eq_N0)) μ) hx.symm).trans
      ((Config.cast_apply_cast D.size_eq_N0 (fun μ x => P.Ub μ (x.cast D.size_eq_N0)) μ (x.cast D.size_eq_N0.symm)).trans (congrArg (P.Ub μ) hx))
  have e2 : Form1.cast D.size_eq_N0 (fun μ x => P.J μ (x.cast D.size_eq_N0)) = P.J := funext fun μ => funext fun x => by
    have hx := Site.cast_cast_symm D.size_eq_N0 x
    exact (congrArg (Form1.cast D.size_eq_N0 (fun μ x => P.J μ (x.cast D.size_eq_N0)) μ) hx.symm).trans
      ((Form1.cast_apply_cast D.size_eq_N0 (fun μ x => P.J μ (x.cast D.size_eq_N0)) μ (x.cast D.size_eq_N0.symm)).trans (congrArg (P.J μ) hx))
  rw [e1, e2]
  exact h1

end CoreLean.WilsonLoop

end
