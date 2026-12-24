module

public import CoreLean.WalkClippedOperatorUnits

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the local kernels are invertible at a configuration small on the cube

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the local operators of `□`
are defined at the admissible pairs (Lemma `cube-small-field`(iii)). `clipped_cube_units3` gives the compressed kernel
of `Δ'_𝖺` of the local sequence (`DeltaP`, compressed by `π1_{Ω_D^□}`) and the block kernel invertible, the inputs of
the holomorphy of `G'_□` and of the block inverse (`blockInvD_analyticAt_cone`): `ops_exist_sfG` at the frame of
`clipped_cube_data_of_agree`, carried to `U` by the locality of the compressed `Δ'_𝖺` (`DeltaP_local`, `units_corner`)
and of `Q'G'^2Q'^*` (`Gp_local`).
* `units_corner`, `clipped_cube_units3`. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SFBounds SFBox CompressedInverse
  SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Compressed kernels with the same compression on the left are equal. -/
lemma units_corner {V : Type*} [AddCommGroup V] [Module ℂ V] (P A B : Module.End ℂ V) (h : P * A = P * B) :
    ckern P A = ckern P B := by
  unfold ckern
  rw [h]

/-- **The scalar and block kernels of the local sequence of a cube are invertible** under the smallness on the cube. -/
theorem clipped_cube_units3 (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let Q := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U
              let Qs := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U
              let GpD := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
              IsUnit (ckern (piF0 hG D) (DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
                IsUnit (ckern (piB T hG D) (Mop GpD Q Qs)) := by
  obtain ⟨m₀, hm₀, a, ha, hExist⟩ := ops_exist_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let log (W : Matˣ) := LogM (W : Mat)
  obtain ⟨hW, B, u, hu, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      U μ x = U' μ x := by
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by rw [hTl]; omega
    have : 2 * T.L ≤ T.R * T.L ^ T.mM :=
      h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    exact_mod_cast this
  have hT2 : 2 ≤ T.mM := hm₀.trans hm
  have hn := hn_of_mM T hT2
  have hUD (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ D)
      (_ : x + unit _ μ ∈ D) : U μ x = U' μ x := hUU μ x (mem_nearD_of_mem hx)
  have hDom (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D :=
    (hW.hwide x hx).1
  have hQp := Qpseq_local' hRM hn hDom hW hUD
  have hQps := QpseqStar_local hQp
  obtain ⟨hKS, hKB, -⟩ := hExist T hTl hm hTr B α D hW.hwide hreg
    (by dsimp [α]; positivity) ha' hBc u hu
  refine ⟨?_, ?_⟩
  · have hc := units_corner (piF0 hG D) _ _ (DeltaP_local hG hUU hQp 1)
    exact (congrArg IsUnit hc).mpr hKS
  · change IsUnit (ckern (piB T hG D) (Mop
      (Gp T hG (fun _ => True) log U 1 D) (Qpseq T (fun _ => True) log U)
      (QpseqStar T (fun _ => True) log U)))
    dsimp only [log]
    rw [Gp_local hG hUU hQp 1, hQp, hQps]
    exact hKB

end WalkLocal
end CoreLean
