module

public import CoreLean.GWB2f
public import CoreLean.SBW40
public import CoreLean.LocalUnitsCubeHolo

@[expose] public section

/-! # `lem:g-walks`: the inputs of holomorphy and covariance of `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms of one cube are holomorphic and
covariant at the admissible pairs, the local operators by Lemma `cube-small-field`(iii). For `𝒢_□ = D^*h_□G_□h_□`:
* `cubeT_cone`: the cone conditions at the layer bonds of the local sequence `cubeT` from `ConeHyp` (as `cubeTR_cone`);
* `clipped_cube_unitG`: the compressed kernel of `Δ_{𝖺,D}` of `cubeT` is invertible at a configuration small on `□̃⁵`
  (`ops_exist_sfG` at the frame of `clipped_cube_data_of_agree`, carried by `DeltaAD_local`);
* `gwG_gauge`: `𝒢_□(𝐔^u)Ad_uJ = Ad_u𝒢_□(𝐔)J` given the covariance of `G_□` (`Ds1_gauge`, `HL_AdF1`);
* `gwG_analyticAt`: `v' ↦ 𝒢_□(𝐔_{v'})J` is analytic at `v` given the cone conditions and the three units of `cubeT`
  at `𝐔_v` (`propagators_analyticAt_cone`, `Dbw_analyticAt_of_links`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

section Cone

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

include hme heM in
/-- **The cone conditions at the layer bonds of `cubeT`** from `ConeHyp`. -/
theorem cubeT_cone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (U : Config N (SequenceAverages.N0 S)) (hQG : ConeHyp q U) :
    ∀ c : SequenceIndex.LBond (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  intro c
  obtain ⟨⟨n, z, μ⟩, hnk, hzT, hzΩ, -, -⟩ := c
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · subst h0
    trivial
  · rcases hzΩ with hzΩ | hzΩ
    · have hzz : dist z z ≤ sp S.L S.k n := by
        rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le
      obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ hzz μ
      exact hQG n hn1 hnk hnj μ (crd S n z) hb0 hb1
    · obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ
        (RetainedUnit.dist_step_le S n μ z) μ
      exact hQG n hn1 hnk hnj μ (crd S n z) hb0 hb1

end Cone

variable [NeZero N]

/-- **The compressed kernel of `Δ_{𝖺,D}` of the local sequence of a cube is invertible** under the smallness on the
cube. -/
theorem clipped_cube_unitG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U α₀ α₁ →
              IsUnit (ckern (piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
                (DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
                  (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
                  (Complex.ofReal_ne_zero.2
                    (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne'))) := by
  obtain ⟨m₀, hm₀, a, ha, hExist⟩ := ops_exist_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  obtain ⟨hW, B, u, hu, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U U (fun _ _ _ => rfl) hα₀ hα₁ hα hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) : U μ x = U' μ x := by
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by rw [hTl]; omega
    have : 2 * T.L ≤ T.R * T.L ^ T.mM := h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    exact_mod_cast this
  have hT2 : 2 ≤ T.mM := hm₀.trans hm
  have hn := hn_of_mM T hT2
  have hUD (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ D) (_ : x + unit _ μ ∈ D) :
      U μ x = U' μ x := hUU μ x (mem_nearD_of_mem hx)
  have hDom (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D := (hW.hwide x hx).1
  have hQp := Qpseq_local' hRM hn hDom hW hUD
  have hQ := Qseq_local' hRM hn hDom hW hUD
  obtain ⟨-, -, hKG⟩ := hExist T hTl hm hTr B (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) D hW.hwide hreg
    (by positivity) ha' hBc u hu
  have hc : ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) =
      ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) := by
    have hl := DeltaAD_local (S := T) hG hUU hQp hQ 1 (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
    unfold ckern
    exact congrArg (fun X => X + (1 - piF1 hG D)) hl
  rw [hc]
  exact hKG

variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- **`𝒢_□(𝐔^u)Ad_uJ = Ad_u𝒢_□(𝐔)J`** given the covariance of `G_□`. -/
lemma gwG_gauge {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN)
    (hGcov : ∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwG hG hM hR hme heM hD (U.gauge u) q (AdF1 u J) = AdF0 u (gwG hG hM hR hme heM hD U q J) := by
  unfold gwG
  simp only [LinearMap.comp_apply, mul_apply_eq_comp]
  rw [HL_AdF1, hGcov, HL_AdF1, Ds1L_apply, Ds1L_apply, Ds1_gauge]

/-- **`v' ↦ 𝒢_□(𝐔_{v'})J` is analytic at `v`** given the cone conditions and the three units of `cubeT` at `𝐔_v`. -/
theorem gwG_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm' : 2 ≤ m')
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    (hKG : IsUnit (ckern (piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
        (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2
          (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne'))))
    (J : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => gwG hG hM hR hme heM hD (Quad.move U v').U q J) v := by
  have hT2 : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM := hm'
  have hn := hn_of_mM _ hT2
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  have hLB := cubeT_cone hme heM hD hq he _ hQG
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hKF hKM hKG
  obtain ⟨hGs, -⟩ := propagators_analyticAt_cone hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hn (fun v' => (Quad.move U v').U)
    (move_val_analyticAt U v) hPts hLB hKF hKM hKG
  have eG : ∀ W : Config N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG W q =
      GsD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) W 1
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') :=
    fun W => vectorCubeGreen_cubeT hme heM hD hG W hq
  have hV : ∀ A : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v := fun A => by
    simp only [eG]
    exact hGs A
  -- the field `w(v') = h_□G_□(𝐔_{v'})h_□J`
  have hw : ∀ ν z, AnalyticAt ℂ (fun v' => HL (hWDir S hM hR hD q)
      (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q (HL (hWDir S hM hR hD q) J)) ν z) v := fun ν z =>
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hV (HL (hWDir S hM hR hD q) J)) ν) z).fun_const_smul
      (c := ((hWDir S hM hR hD q z : ℝ) : ℂ))
  refine analyticAt_pi_iff.2 fun x => ?_
  have e : ∀ v', gwG hG hM hR hme heM hD (Quad.move U v').U q J x =
      ∑ ν, Dbw ((SequenceAverages.a0 S : ℝ) : ℂ) (Quad.move U v').U ν
        (HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q
          (HL (hWDir S hM hR hD q) J)) ν) x := fun v' => by
    unfold gwG
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, Ds1L_apply]
    rfl
  simp only [e]
  refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
  exact Dbw_analyticAt_of_links _ (U := fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
    (fun z => hw ν z) ν x

end WalkFamilies
end CoreLean

end
