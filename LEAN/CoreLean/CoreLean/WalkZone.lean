module

public import CoreLean.RemPhiStepLocal
public import CoreLean.ParamFinalG
public import CoreLean.ParamLocalisationC
public import CoreLean.WalkSupport

@[expose] public section

/-! # The zone of the walks

The operators of the walks read a quadruple on the sets `□^{(r+9)}`, `r ≤ R_W`, of the walk cubes `□` only. Their union
is the zone of the walks (`walkZone`). It lies in the support of a step (`walkZone_subset`), and `Y ∩ walkZone` splits
the walks in `Y` (`splitBy_inter_walkZone`), so the locality of the function with parameters (`PFConclusions`(iv))
applies with `C ∩ walkZone` in place of `C`. The function vanishes at the bonds which do not start in the sets `□^{(4)}`,
so its part on `C` is the same at two quadruples which agree on `C ∩ walkZone` (`PFConclusions.local_zone`). A form which vanishes at the bonds outside the sets `□^{(4)}` is nonzero only at bonds
whose neighbourhood of radius `2a₀` lies in the zone (`near_mem_walkZone`). At a plaquette on whose bonds the form
vanishes, the two terms of `Φ_□(𝐀) = A(ζ_□, e^{ia₀𝐀}𝐔) − A(ζ_□, 𝐔)` cancel. Hence `Φ_□` reads the configuration in the
zone only (`phiBox_step_zone`).
* `walkZone`, `enl_subset_walkZone`, `walkZone_subset`, `splitBy_inter_walkZone`, `near_mem_walkZone`,
  `PFConclusions.near_zone`, `PFConclusions.local_zone`, `phiBox_congr_or`, `phiBox_step_zone`. -/

open Set

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity RetainedUnit

section Zone

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The zone of the walks**: the union of the sets `□^{(r+9)}`, `r ≤ R_W`, of the walk cubes. -/
def walkZone (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ ∃ r ≤ RW, x ∈ enl q (r + 9)}

variable {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

theorem enl_subset_walkZone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW) :
    enl q (r + 9) ⊆ walkZone hD RW := fun _ hx => ⟨q, hq, r, hr, hx⟩

/-- **`Y ∩ walkZone` splits the walks in `Y`**: each of the sets `□^{(r+9)}` in `Y` lies in it. -/
theorem splitBy_inter_walkZone (Y : Set (Site (SequenceAverages.N0 S))) :
    SplitBy (hD := hD) (RW := RW) Y (Y ∩ walkZone hD RW) :=
  fun _ hq _ hr hY => Or.inl (subset_inter hY (enl_subset_walkZone hq hr))

/-- **The points within `2a₀` of a point of `□^{(4)}` lie in the zone.** -/
theorem near_mem_walkZone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {z z' : Site (SequenceAverages.N0 S)} (hz : z ∈ enl q 4) (h : dist (S.ef z') (S.ef z) ≤ 2 * a0 S) :
    z' ∈ walkZone hD RW := by
  refine enl_subset_walkZone hq (Nat.zero_le RW) ?_
  have h1 : dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hz
  have h2 := a0_le_sM (S := S) q.1 hM
  have h3 := a0_pos S
  have h4 := dist_triangle (S.ef z') (S.ef z) (cubeC hM hR (q := q))
  show dist (S.ef z') (cubeC hM hR (q := q)) ≤ (((0 + 9 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast at h1 ⊢
  linarith only [h, h1, h2, h3, h4]

end Zone

open scoped Classical Matrix.Norms.L2Operator in
/-- **The points within `2a₀` of a bond at which the function with parameters is nonzero lie in the zone.** -/
theorem PFConclusions.near_zone {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {hG : G.LieInput}
    {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type}
    {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    {σ : Finset (Tor (ellT S.L S.mT))} (hσ : (σ : Set (Tor (ellT S.L S.mT))) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ}
    {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    {𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ} (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (μ : Fin 4) (z : Site (SequenceAverages.N0 S))
    (hz : (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val μ z ≠ 0)
    (z' : Site (SequenceAverages.N0 S)) (hz' : dist (S.ef z') (S.ef z) ≤ 2 * a0 S) : z' ∈ walkZone hD RW := by
  obtain ⟨-, hiii, -⟩ := hPF σ hσ U t v hv hs hadm ht
  have hZ : S.ef z ∈ ZSigma hD m n Yc σ := by
    by_contra hcon
    exact hz ((hiii 𝔟 h𝔟 h𝔟s).1 μ z hcon)
  obtain ⟨q, hq, -, y, hy, hyz⟩ := hZ
  rw [emb_injective S.Lpos (N0_eq S) hyz] at hy
  exact near_mem_walkZone hq hy hz'

open scoped Classical Matrix.Norms.L2Operator in
/-- **The locality (iv) of the function with parameters for quadruples which agree in `C ∩ walkZone` only.** -/
theorem PFConclusions.local_zone {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {hG : G.LieInput}
    {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type}
    {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    {σ : Finset (Tor (ellT S.L S.mT))} (hσ : (σ : Set (Tor (ellT S.L S.mT))) ⊆ paramCubes (S := S) m n Yc)
    {U U' : Config N (SequenceAverages.N0 S)} {t t' : σ → ℂ}
    {v v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hv' : LieCQuad G v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U' v')) (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht' : ∀ c, ‖t' c‖ < Real.exp κp)
    {C : Set (Tor (ellT S.L S.mT))}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C))
    (hEq : (Quad.move U v).EqOn (Quad.move U' v') (S.ef ⁻¹' C ∩ walkZone hD RW))
    (htt : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) →
        extendParam σ t c = extendParam σ t' c)
    {𝔟 𝔟' : retainedTripleSetRows (ZSigma hD m n Yc σ) → Matrix (Fin N) (Fin N) ℂ} (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟' : ∀ c, 𝔟' c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (h𝔟s' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟' ≤ c₁₂)
    (hrow : rowP (ZSigma hD m n Yc σ) C 𝔟 = rowP (ZSigma hD m n Yc σ) C 𝔟') :
    formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t') (Quad.move U' v') 𝔟').val =
      formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v) 𝔟).val := by
  obtain ⟨-, hiii, -, hiv, -⟩ := hPF σ hσ U t v hv hs hadm ht
  obtain ⟨-, hiii', -⟩ := hPF σ hσ U' t' v' hv' hs' hadm' ht'
  have hC : S.ef ⁻¹' (C ∩ S.ef '' walkZone hD RW) = S.ef ⁻¹' C ∩ walkZone hD RW := by
    rw [preimage_inter, preimage_image_eq _ fun _ _ h => emb_injective S.Lpos (N0_eq S) h]
  have h1 := hiv (C ∩ S.ef '' walkZone hD RW) U' t' v' hv' hs' hadm' ht'
    (fun q hq r hr hY => by
      rw [hC]
      exact (hsplit q hq r hr hY).imp (fun h => subset_inter h (enl_subset_walkZone hq hr))
        fun h => h.mono_right inter_subset_left)
    (by rw [hC]; exact hEq) (fun c hc ⟨x, hx, hxc⟩ => htt c hc ⟨x, hx.1, hxc⟩) 𝔟 𝔟' h𝔟 h𝔟' h𝔟s h𝔟s'
    (funext fun c => by
      have h2 := congrFun hrow c
      unfold rowP at h2 ⊢
      by_cases hc : c.val.1.2.1 ∈ C ∩ S.ef '' walkZone hD RW
      · simpa only [hc, hc.1, ↓reduceIte] using h2
      · simp only [hc, ↓reduceIte])
  -- outside the zone the two functions vanish
  funext μ x
  have h3 := congrFun (congrFun h1 μ) x
  unfold formP at h3 ⊢
  by_cases hx : S.ef x ∈ C
  swap
  · simp only [hx, ↓reduceIte]
  by_cases hz : S.ef x ∈ S.ef '' walkZone hD RW
  · simpa only [mem_inter_iff, hx, hz, and_self, ↓reduceIte] using h3
  · have hZ : S.ef x ∉ ZSigma hD m n Yc σ := by
      rintro ⟨q, hq, -, y, hy, hyx⟩
      exact hz ⟨y, near_mem_walkZone hq hy (by rw [dist_self]; have := a0_pos S; positivity), hyx⟩
    simp only [hx, ↓reduceIte]
    exact ((hiii' 𝔟' h𝔟' h𝔟s').1 μ x hZ).trans ((hiii 𝔟 h𝔟 h𝔟s).1 μ x hZ).symm

/-- **The zone of the walks lies in the support of the step.** -/
theorem walkZone_subset {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {W : Set (Site (SequenceAverages.N0 S))}
    (h : IsWalkSupport S n mw RW ΩD W) : walkZone hD RW ⊆ W := by
  rintro x ⟨q, hq, r, hr, hx⟩
  exact h.enl_subset hq hr hx

end WalkFamilies

namespace DirectAction

variable {N n : ℕ} [NeZero n]

/-- **`Φ_□` at two pairs `(𝐔, 𝐀)`** which, at each plaquette `p` with `ζ(x_p) ≠ 0`, agree on the bonds of `p` or have
forms which vanish there: in the second case the two terms of the plaquette cancel. -/
theorem phiBox_congr_or (ζ : Site n → ℝ) (U U' : Config N n) (η : ℝ) (A A' : Form1 N n)
    (h : ∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ((U μ x = U' μ x ∧ U ν (x + unit n μ) = U' ν (x + unit n μ) ∧ U μ (x + unit n ν) = U' μ (x + unit n ν) ∧
        U ν x = U' ν x) ∧
      (A μ x = A' μ x ∧ A ν (x + unit n μ) = A' ν (x + unit n μ) ∧ A μ (x + unit n ν) = A' μ (x + unit n ν) ∧
        A ν x = A' ν x)) ∨
      ((A μ x = 0 ∧ A ν (x + unit n μ) = 0 ∧ A μ (x + unit n ν) = 0 ∧ A ν x = 0) ∧
        (A' μ x = 0 ∧ A' ν (x + unit n μ) = 0 ∧ A' μ (x + unit n ν) = 0 ∧ A' ν x = 0))) :
    phiBox ζ U η A = phiBox ζ U' η A' := by
  have hz : ∀ (V : Config N n) (B : Form1 N n) (x : Site n) (μ ν : Fin 4),
      (B μ x = 0 ∧ B ν (x + unit n μ) = 0 ∧ B μ (x + unit n ν) = 0 ∧ B ν x = 0) →
      plaq (expMul (η : ℂ) B V) μ ν x = plaq V μ ν x := by
    rintro V B x μ ν ⟨b1, b2, b3, b4⟩
    rw [plaq_eq, plaq_eq]
    simp only [expMul, b1, b2, b3, b4, smul_zero, expU_zero, one_mul]
  unfold phiBox actionW
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases hμν : μ < ν
  swap
  · simp only [hμν, ↓reduceIte]
  simp only [hμν, ↓reduceIte]
  by_cases hζ : ζ x = 0
  · rw [hζ]; simp
  unfold actionTerm
  rcases h x hζ μ ν hμν with ⟨⟨u1, u2, u3, u4⟩, ⟨a1, a2, a3, a4⟩⟩ | ⟨h0, h0'⟩
  · have hp : plaq U μ ν x = plaq U' μ ν x := by rw [plaq_eq, plaq_eq, u1, u2, u3, u4]
    have hq : plaq (expMul (η : ℂ) A U) μ ν x = plaq (expMul (η : ℂ) A' U') μ ν x := by
      rw [plaq_eq, plaq_eq]
      simp only [expMul, u1, u2, u3, u4, a1, a2, a3, a4]
    rw [hp, hq]
  · rw [hz U A x μ ν h0, hz U' A' x μ ν h0', sub_self, sub_self]

end DirectAction

namespace StepCubes

open Lattices SeqDom SequenceAverages

variable {N : ℕ} (S : SeqDom)

/-- **`Φ_□` reads the configuration in a set `Z` only**, if `Z` contains the points within `2a₀` of the bonds at which the
form is nonzero. -/
theorem phiBox_step_zone [NeZero (SequenceAverages.N0 S)] (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ}
    (k : Fin 4 → Fin (stepQ S n)) (Z : Set (Site (SequenceAverages.N0 S)))
    (U U' : Config N (SequenceAverages.N0 S)) (η : ℝ) (A A' : Form1 N (SequenceAverages.N0 S))
    (hA : ∀ κ z, S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c →
      S.ef (z + unit _ κ) ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c → A κ z = A' κ z)
    (hU : ∀ κ z, S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c →
      S.ef (z + unit _ κ) ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c → z ∈ Z → z + unit _ κ ∈ Z →
      U κ z = U' κ z)
    (hZ : ∀ κ z, A κ z ≠ 0 → ∀ z', dist (S.ef z') (S.ef z) ≤ 2 * a0 S → z' ∈ Z) :
    DirectAction.phiBox (stepZeta S n k) U η A = DirectAction.phiBox (stepZeta S n k) U' η A' := by
  have h6 := a0_le_stepSide S hM6 n
  have hin : ∀ x z : Site (SequenceAverages.N0 S), stepZeta S n k x ≠ 0 → dist (S.ef z) (S.ef x) ≤ a0 S →
      S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c := fun x z hζ hz => by
    obtain ⟨c, hc, hzc⟩ := mem_stepCells_of_near S n k (S.ef z) (corner_near S k x z hζ hz h6)
    exact Set.mem_biUnion hc hzc
  refine DirectAction.phiBox_congr_or _ U U' η A A' fun x hζ μ ν hμν => ?_
  have hne : μ ≠ ν := ne_of_lt hμν
  have d0 : dist (S.ef x) (S.ef x) ≤ a0 S := by rw [dist_self]; exact (a0_pos S).le
  have dμ := WalkFamilies.dist_ef_add_unit x μ
  have dν := WalkFamilies.dist_ef_add_unit x ν
  have dμν := CoreLean.WalkFamilies.dist_ef_diag S x hne
  have dνμ : dist (S.ef (x + unit _ ν + unit _ μ)) (S.ef x) ≤ a0 S := by rw [add_right_comm]; exact dμν
  have h0 := hin x x hζ d0
  have hμ := hin x _ hζ dμ
  have hν := hin x _ hζ dν
  have hμν' := hin x _ hζ dμν
  have hνμ := hin x _ hζ dνμ
  have a1 := hA μ x h0 hμ
  have a2 := hA ν (x + unit _ μ) hμ hμν'
  have a3 := hA μ (x + unit _ ν) hν hνμ
  have a4 := hA ν x h0 hν
  by_cases hz : A μ x = 0 ∧ A ν (x + unit _ μ) = 0 ∧ A μ (x + unit _ ν) = 0 ∧ A ν x = 0
  · exact Or.inr ⟨hz, a1 ▸ hz.1, a2 ▸ hz.2.1, a3 ▸ hz.2.2.1, a4 ▸ hz.2.2.2⟩
  -- a bond of the plaquette at which the form is nonzero: the corners lie in `Z`
  obtain ⟨κ, w, hw, hκ⟩ : ∃ κ w, dist (S.ef w) (S.ef x) ≤ a0 S ∧ A κ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz ⟨hcon μ x d0, hcon ν _ dμ, hcon μ _ dν, hcon ν x d0⟩
  have hin' : ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S → z ∈ Z := fun z hz' => hZ κ w hκ z (by
    have h1 := dist_triangle_right (S.ef z) (S.ef w) (S.ef x)
    linarith only [h1, hz', hw])
  exact Or.inl ⟨⟨hU μ x h0 hμ (hin' _ d0) (hin' _ dμ), hU ν _ hμ hμν' (hin' _ dμ) (hin' _ dμν),
    hU μ _ hν hνμ (hin' _ dν) (hin' _ dνμ), hU ν x h0 hν (hin' _ d0) (hin' _ dν)⟩, ⟨a1, a2, a3, a4⟩⟩

end StepCubes
end CoreLean
