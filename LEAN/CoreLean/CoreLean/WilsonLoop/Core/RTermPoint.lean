module

public import CoreLean.WilsonLoop.Core.CollectedClass
public import CoreLean.WilsonLoop.Core.FinerPointSum
public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.RPartLink

/-!
# The `𝐑`-terms at a regular field

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The `𝐑`-terms": an `𝐑`-term of the scale `j` at a real field which is regular in the unit `a_i`, `i > j`, differs from its value at the
trivial pair by the factor `(a_j/a_i)⁴`, as a term of the second family (`exists_norm_sum_second_le`).  The hypothesis on the term is that its domain contains the pairs which are joined to the
real ones within the sets of the constructions.

* `TrivTerm.mono_set`: the properties near the trivial pair on a larger set.
* `RTermFamily.IsDefinedOnJoined.trivTerm`: an `𝐑`-term has these properties on `X^{∼3}`.
* `RTermFamily.IsBounded.norm_sum_sub_trivial_le`, `exists_norm_sum_rTerm_le`: the sums over the domains which contain a given cube, without and with the regularity of the field.
-/

@[expose] public section

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The properties of a term near the trivial pair on a larger set.** -/
theorem TrivTerm.mono_set {S : SeqDom} {hG : G.LieInput} {X Y : Set (Tor (ellT S.L S.mT))} (h : X ⊆ Y) {j : ℕ} {β : ℝ} {w : QWeights}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w 𝔇 f ϱ) : TrivTerm hG Y j β w 𝔇 f ϱ := by
  have hs : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S Y := preimage_mono h
  refine ⟨fun P hP => hf.mem P ((semZ_mono_set h P).trans_lt hP), fun P hP => hf.holo P ((semZ_mono_set h P).trans_lt hP), fun P hP => hf.bound P ((semZ_mono_set h P).trans_lt hP),
    fun q hq q' hq' hr u hu h1 h2 => hf.gauge q hq q' hq' hr u hu (fun μ x hx => h1 μ x ⟨hs hx.1, hs hx.2⟩) fun μ x hx => h2 μ x ⟨⟨hs hx.1.1, hs hx.1.2⟩, fun ν hν => ?_⟩⟩
  exact ⟨plaqIn_mono S hs (hx.2 ν hν).1, plaqIn_mono S hs (hx.2 ν hν).2⟩

/-- **An `𝐑`-term which is defined at the pairs of the constructions has the properties near the trivial pair**, on the set `X^{∼3}` (Core `lem:trivial-coordinates`(i), `def:other-terms`(i)). -/
theorem RTermFamily.IsDefinedOnJoined.trivTerm {S : SeqDom} {hG : G.LieInput} {j : ℕ} {hj : j ≤ S.k} {R : RTermFamily N (stepGrid S hj)} {r r' : CubeGrid (SequenceAverages.N0 S)}
    {𝔘 : (X : Finset (stepGrid S hj).Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)}
    (hdef : R.IsDefinedOnJoined (hj := hj) r' Q ρ 𝓡) {X : Finset (stepGrid S hj).Idx} (hX : X ∈ Cubes.domains (stepGrid S hj).num) (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L)
    (hM : 1 ≤ S.mM) (hρ : ρ.IsValid N S.L) (h0 : ∀ i, 0 < ρ.ρ₀ i) (hc : 0 < ρ.c) (hjk : j + 1 ≤ S.k) {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) (hk' : j + 1 ≤ k') :
    TrivTerm hG (gset S j (enlargeIter 3 X)) j Q.βd (ρ.trivWeights S.L j) (R.pairSet X) (R.onPairs X) (ϱ * Real.exp (-κ * (stepGrid S hj).linSize X)) := by
  have h1 : gset S j (enlargeIter R.width X) ⊆ gset S j (enlargeIter 3 X) := by
    have h2 : enlargeIter R.width X ⊆ enlargeIter 3 X := by
      rcases hR.width_eq with h | h
      · rw [h]
        exact subset_enlargeIter 3 X
      · rw [h]
    exact gset_mono h2
  refine TrivTerm.mono_set h1 (hR.trivTerm hX (Y := gset S j (enlargeIter R.width X)) (sites_subset_fineSet subset_rfl) (Ω := fun _ => Set.univ) (fun P F hP e1 e2 e3 => ?_) hComplex hL hM hρ h0 hc hjk
    h𝓡 hk' rfl fun _ _ => subset_rfl)
  exact (hdef X (Cubes.mem_domains.1 hX) P F hP (fun x _ z _ => by rw [e2]; exact mem_univ _) ⟨by rw [e2], fun _ _ _ _ _ _ => by rw [e2]; exact mem_univ _⟩ e1 e3).mem

/-- **The sum over the domains which contain a cube of the `𝐑`-terms**, with their values at the trivial pair, without the regularity of the field. -/
theorem RTermFamily.IsBounded.norm_sum_sub_trivial_le {n : ℕ} [NeZero n] {π : CubeGrid n} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid n} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 r ϱ κ) (hκ : kappaC + 1 ≤ κ) (h₀ : 0 ≤ ϱ) {b : π.Idx} {s : Finset (Finset π.Idx)} {q q' : ∀ X : Finset π.Idx, PairOn N (R.sites X)}
    (hs : ∀ X ∈ s, X ∈ Cubes.domains π.num ∧ b ∈ X ∧ q X ∈ R.domain X ∧ q' X ∈ R.domain X) :
    ‖∑ X ∈ s, (R X (q X) - R X (q' X))‖ ≤ 2 * ϱ * (24 * Real.exp 1 * PolymerGrid.D7) := by
  refine norm_sum_domains_le (c := π) (z := b) hκ (by linarith only [h₀]) (fun X hX => ⟨(hs X hX).1, mem_pointsIn.2 (mem_unionSites.2 (by rw [cubeOf_centre]; exact (hs X hX).2.1))⟩) fun X hX => ?_
  obtain ⟨h1, -, h3, h4⟩ := hs X hX
  have h5 : 1 ≤ (1 + π.linSize X) ^ 4 := one_le_pow₀ (by linarith only [linSize_nonneg X (g := π)])
  refine (norm_sub_le _ _).trans ((add_le_add (hR.norm_le X h1 _ h3) (hR.norm_le X h1 _ h4)).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [h₀]) h5) (Real.exp_pos _).le

/-- **The `𝐑`-terms of a scale `j` of the domains which contain a cube, at a field which is regular near it in the unit `a_p`, `p > j`** (Core `prop:lower-scale-chain`, "The `𝐑`-terms", and
`lem:finer-sum`): the sum of the terms without their values at the trivial pair has the factor `L^{-4(p-j)}`. -/
theorem exists_norm_sum_rTerm_le [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c Bt : ℝ), 0 < c ∧ 0 ≤ Bt ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → 1 ≤ C.eM → ∀ {R₁ : ℕ} [NeZero R₁] (D : DomainSeq C.toScales C.eM C.eM_le_mT R₁) {p : ℕ}, p + 1 ≤ C.k →
      ∀ (hp : p ≤ C.k) {j : ℕ}, 1 ≤ j → ∀ (hjp : j < p) {R : RTermFamily N (C.pi j (hjp.le.trans hp))} {𝔘 : (X : Finset (C.pi j (hjp.le.trans hp)).Idx) → Set (PairOn N (R.sites X))}
        {r : CubeGrid C.size} {r' : CubeGrid (SequenceAverages.N0 D.toSeqDom)} {ϱ κ : ℝ}, 0 ≤ ϱ → kappaC + 1 ≤ κ → R.IsBounded G 𝔘 r ϱ κ →
      ∀ {Q : PairSetting hG D.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D.toSeqDom N)},
        (R.castGrid D.size_eq_N0 (stepGrid D.toSeqDom (hjp.le.trans hp)) rfl).IsDefinedOnJoined (hj := hjp.le.trans hp) r' Q ρ 𝓡 →
        ρ.IsValid N C.L → (∀ i, 0 < ρ.ρ₀ i) → 0 < ρ.c → trivialRoot D.toSeqDom N C.k ∈ 𝓡 → ∀ {Λ : ℝ}, 0 ≤ Λ → (ρ.trivWeights C.L j).Le N Λ →
      ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size} {b : (C.pi j (hjp.le.trans hp)).Idx},
      (∀ q ∈ plaquettesIn (siteBox ((C.pi j (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b' ∈ innerBondsIn (siteBox ((C.pi j (hjp.le.trans hp)).centre b) (14 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b'.1 b'.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ {T : ℝ}, 0 < T → Bt * (C.M * α) ≤ T → α ≤ T → T ≤ 1 / 64 → ∀ {s : Finset (Finset (C.pi j (hjp.le.trans hp)).Idx)},
      (∀ X ∈ s, X ∈ Cubes.domains (C.pi j (hjp.le.trans hp)).num ∧ b ∈ X ∧ PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig ∈ R.domain X) →
      ‖∑ X ∈ s, (R X (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig) - R X (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ 1))‖ ≤
        ϱ * (finerConst Λ (finerLam D.toSeqDom) T ((C.M : ℝ) / 2) / ((C.L : ℝ) ^ (p - j)) ^ 4) * (24 * Real.exp 1 * PolymerGrid.D7) := by
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_norm_finer_real_sub_le (N := N) hG hsimple hL
  refine ⟨m₀, c, Bt, hc, hBt, ?_⟩
  intro C hCL hM heM R₁ _ D p hpk hp j h1j hjp R 𝔘 r r' ϱ κ hϱ hκ hR Q ρ 𝓡 hdef hρ h0 hρc h𝓡 Λ hΛ hw₀ α hα hαc U b hplaq hcur T hT0 hT hαT hT1 s hs
  have hK : 0 ≤ finerConst Λ (finerLam D.toSeqDom) T ((C.M : ℝ) / 2) := finerConst_nonneg
  refine norm_sum_domains_le (c := C.pi j (hjp.le.trans hp)) (z := b) hκ (mul_nonneg hϱ (div_nonneg hK (by positivity)))
    (fun X hX => ⟨(hs X hX).1, mem_pointsIn.2 (mem_unionSites.2 (by rw [cubeOf_centre]; exact (hs X hX).2.1))⟩) fun X hX => ?_
  obtain ⟨hXd, hb, hXU⟩ := hs X hX
  have hsz : FinerIdx.size (S := D.toSeqDom) (hn := hp) ⟨⟨j, hjp.trans (Nat.lt_succ_self p)⟩, X⟩ = (C.pi j (hjp.le.trans hp)).linSize X := by
    refine (CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) hp ⟨j, hjp.trans (Nat.lt_succ_self p)⟩) (Cubes.mem_domains.1 hXd)).trans (Eq.trans ?_ (CubeGrid.linSize_eq_size _ (Cubes.mem_domains.1 hXd)).symm)
    congr 1
  obtain ⟨R', hR'⟩ : ∃ R', R' = R.castGrid D.size_eq_N0 (stepGrid D.toSeqDom (hjp.le.trans hp)) rfl := ⟨_, rfl⟩
  have hval : ∀ V : Config N C.size, ((V.cast D.size_eq_N0, current (C.spacing 0 : ℂ) hG (V.cast D.size_eq_N0)) ∈ R'.pairSet X ↔ PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ V ∈ R.domain X) ∧
      R'.onPairs X (V.cast D.size_eq_N0, current (C.spacing 0 : ℂ) hG (V.cast D.size_eq_N0)) = R X (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ V) := fun V => by
    rw [← form1_cast_current (C.spacing 0 : ℂ) hG D.size_eq_N0 V, hR']
    exact (RTermFamily.castGrid_spec R D.size_eq_N0 (stepGrid D.toSeqDom (hjp.le.trans hp)) rfl (X := X) (X' := X)
      fun x => iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid D (hjp.le.trans hp) x))).1 V (current (C.spacing 0 : ℂ) hG V)
  have h1 := (hval 1).2
  rw [Config.cast_one, current_one] at h1
  obtain ⟨𝔘', r'', hRb⟩ := hR.castGrid D.size_eq_N0 (stepGrid D.toSeqDom (hjp.le.trans hp)) rfl
  have hf := RTermFamily.IsDefinedOnJoined.trivTerm hRb hdef (X := X) hXd hComplex (show 28 ≤ C.L by omega) heM hρ h0 hρc (show j + 1 ≤ C.k by omega) h𝓡 (show j + 1 ≤ C.k by omega)
  have h3 : (stepGrid D.toSeqDom (hjp.le.trans hp)).linSize X = (C.pi j (hjp.le.trans hp)).linSize X := hsz
  rw [← hR', h3] at hf
  have h2 := H C hCL hM D hpk hp (i := ⟨⟨j, hjp.trans (Nat.lt_succ_self p)⟩, X⟩) (Cubes.mem_domains.1 hXd) h1j hjp hb hα hαc hplaq hcur hT0 hT hαT hT1 Q.βd_pos.le Q.βd_lt_one.le hΛ hw₀ hf
    (by rw [D.aC_toSeqDom]; exact (hval _).1.2 hXU) (by rw [D.aC_toSeqDom, (hval _).2]; exact hR.norm_le X hXd _ hXU)
  rw [D.aC_toSeqDom, (hval _).2, h1, hsz] at h2
  refine h2.trans (le_of_eq ?_)
  ring

end CoreLean.WilsonLoop

end
