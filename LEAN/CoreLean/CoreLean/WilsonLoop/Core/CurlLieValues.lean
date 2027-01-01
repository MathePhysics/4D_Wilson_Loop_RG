module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
public import CoreLean.WilsonLoop.Core.TwoFormAverageMap

/-!
# Lie algebra values and skew symmetry of the curl and its average

## Main statements

* `MultiscaleAverages.firstQ2_sub_mem_and_swap` preserves both properties when averaging
  a fine two-form and subtracting a coarse two-form.
* `curl_mem_and_swap` proves both properties for the curvature difference minus the
  covariant curl at a plaquette.

## References

Supplement `eq:two-form-average`, `eq:gradient-representation`, `prop:two-run-gradients`.
-/

public section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace MultiscaleAverages

/-- The mean in Supplement `eq:two-form-average` minus a coarse two-form is complex Lie valued
and skew at a plaquette if both inputs have these properties at the indicated sites. -/
theorem firstQ2_sub_mem_and_swap (hG : G.LieInput) {h m k : ℕ}
    {V : Config N (nn h m (k + 1) 0)} (hV : LatticeKappa.IsGField G V)
    {K : Form2 N (nn h m (k + 1) 0)} {J : Form2 N (nn h m k 0)}
    {i j : Fin 4} {x : Site (nn h m k 0)}
    (hK : ∀ z, K i j z ∈ G.lieC ∧ K i j z = -K j i z)
    (hJ : J i j x ∈ G.lieC ∧ J i j x = -J j i x) :
    (firstQ2 V K - J) i j x ∈ G.lieC ∧ (firstQ2 V K - J) i j x = -(firstQ2 V K - J) j i x := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) x
  simp only [Pi.sub_apply, firstQ2_apply, Form2.cast_apply_cast]
  refine ⟨(G.lieCSubmodule hG).sub_mem
    (Q2step_mem_lieC hG hV fun _ _ _ _ _ ↦ (hK _).1) hJ.1, ?_⟩
  rw [Q2step_swap (μ := j) (ν := i) (K := K) (fun _ _ _ _ _ ↦ (hK _).2), hJ.2,
    neg_sub_neg, neg_sub]

end MultiscaleAverages

variable {hG : G.LieInput}

/-- The first entry of `eq:gradient-representation` is complex Lie valued and skew at a
plaquette where the background and argument have the required values. -/
theorem curl_mem_and_swap {n : ℕ} [NeZero n] {a : ℂ} {U W : Config N n} {X : Form1 N n}
    {x : Site n} (hU : ∀ κ, U κ x ∈ G.carrier) (hX : ∀ κ, X κ x ∈ G.lieC)
    (hX' : ∀ κ κ', X κ (x + unit n κ') ∈ G.lieC) (i j : Fin 4) :
    (curv a hG W - curv a hG U - D1 a U X) i j x ∈ G.lieC ∧
    (curv a hG W - curv a hG U - D1 a U X) i j x =
      -(curv a hG W - curv a hG U - D1 a U X) j i x := by
  have hF (V : Config N n) : curv a hG V i j x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)
  refine ⟨(G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hF _) (hF _))
    (D1_mem_lieC hG hU hX hX'), ?_⟩
  simp only [Pi.sub_apply, curv_antisymm a hG W j i, curv_antisymm a hG U j i, D1]
  abel

end CoreLean
