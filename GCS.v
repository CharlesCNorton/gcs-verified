(******************************************************************************)
(*                                                                            *)
(*                         Glasgow Coma Scale Scoring                         *)
(*                                                                            *)
(*     Formalization of Glasgow Coma Scale (GCS) neurological assessment:     *)
(*     Eye response (E1-E4), Verbal response (V1-V5), Motor response (M1-M6). *)
(*     Decision predicates for severity classification (mild/moderate/severe) *)
(*     and intubation adjustment per Teasdale-Jennett criteria.               *)
(*                                                                            *)
(*     Reference: Teasdale G, Jennett B. Assessment of coma and impaired      *)
(*     consciousness. Lancet. 1974;2(7872):81-84.                             *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 6, 2026                                                  *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Lists.List.
Import ListNotations.

(******************************************************************************)
(* SECTION 1: SUBSCALE RESPONSES                                              *)
(******************************************************************************)

(* Eye Opening Response (E): 1-4 *)
Inductive EyeResponse : Type :=
  | E1_None           (* no eye opening *)
  | E2_ToPain         (* opens to pain *)
  | E3_ToSound        (* opens to sound/speech *)
  | E4_Spontaneous.   (* opens spontaneously *)

(* Verbal Response (V): 1-5 *)
Inductive VerbalResponse : Type :=
  | V1_None           (* no verbal response *)
  | V2_Incomprehensible (* incomprehensible sounds *)
  | V3_Inappropriate  (* inappropriate words *)
  | V4_Confused       (* confused speech *)
  | V5_Oriented.      (* oriented and conversing *)

(* Motor Response (M): 1-6 *)
Inductive MotorResponse : Type :=
  | M1_None           (* no motor response *)
  | M2_Extension      (* abnormal extension — decerebrate *)
  | M3_Flexion        (* abnormal flexion — decorticate *)
  | M4_Withdrawal     (* withdrawal from pain *)
  | M5_Localizing     (* localizes pain *)
  | M6_Obeys.         (* obeys commands *)

(******************************************************************************)
(* SECTION 2: NUMERIC SCORES                                                  *)
(******************************************************************************)

Definition eye_score (e : EyeResponse) : nat :=
  match e with
  | E1_None        => 1
  | E2_ToPain      => 2
  | E3_ToSound     => 3
  | E4_Spontaneous => 4
  end.

Definition verbal_score (v : VerbalResponse) : nat :=
  match v with
  | V1_None             => 1
  | V2_Incomprehensible => 2
  | V3_Inappropriate    => 3
  | V4_Confused         => 4
  | V5_Oriented         => 5
  end.

Definition motor_score (m : MotorResponse) : nat :=
  match m with
  | M1_None       => 1
  | M2_Extension  => 2
  | M3_Flexion    => 3
  | M4_Withdrawal => 4
  | M5_Localizing => 5
  | M6_Obeys      => 6
  end.

Definition gcs_total (e : EyeResponse) (v : VerbalResponse) (m : MotorResponse) : nat :=
  eye_score e + verbal_score v + motor_score m.

(******************************************************************************)
(* SECTION 3: SCORE BOUNDS                                                    *)
(******************************************************************************)

(* Minimum GCS is 3 (E1 + V1 + M1) *)
Theorem gcs_min : forall e v m,
  gcs_total e v m >= 3.
Proof.
  intros e v m.
  unfold gcs_total.
  destruct e; destruct v; destruct m; simpl; lia.
Qed.

(* Maximum GCS is 15 (E4 + V5 + M6) *)
Theorem gcs_max : forall e v m,
  gcs_total e v m <= 15.
Proof.
  intros e v m.
  unfold gcs_total.
  destruct e; destruct v; destruct m; simpl; lia.
Qed.

(* Score is always in [3, 15] *)
Theorem gcs_bounds : forall e v m,
  3 <= gcs_total e v m <= 15.
Proof.
  intros e v m. split.
  - apply gcs_min.
  - apply gcs_max.
Qed.

(* Minimum is achieved only by E1, V1, M1 *)
Theorem gcs_min_unique : forall e v m,
  gcs_total e v m = 3 ->
  e = E1_None /\ v = V1_None /\ m = M1_None.
Proof.
  intros e v m H.
  unfold gcs_total in H.
  destruct e; destruct v; destruct m; simpl in H; try discriminate;
  repeat split; reflexivity.
Qed.

Theorem gcs_min_achievable :
  gcs_total E1_None V1_None M1_None = 3.
Proof. reflexivity. Qed.

(* Maximum is achieved only by E4, V5, M6 *)
Theorem gcs_max_unique : forall e v m,
  gcs_total e v m = 15 ->
  e = E4_Spontaneous /\ v = V5_Oriented /\ m = M6_Obeys.
Proof.
  intros e v m H.
  unfold gcs_total in H.
  destruct e; destruct v; destruct m; simpl in H; try discriminate;
  repeat split; reflexivity.
Qed.

Theorem gcs_max_achievable :
  gcs_total E4_Spontaneous V5_Oriented M6_Obeys = 15.
Proof. reflexivity. Qed.

(******************************************************************************)
(* SECTION 4: SEVERITY CLASSIFICATION                                         *)
(******************************************************************************)

(* Standard GCS severity thresholds:
   Severe:   3-8
   Moderate: 9-12
   Mild:     13-15  *)

Inductive Severity : Type :=
  | Severe
  | Moderate
  | Mild.

Definition classify_severity (score : nat) : option Severity :=
  if Nat.leb score 8  then Some Severe   else
  if Nat.leb score 12 then Some Moderate else
  if Nat.leb score 15 then Some Mild     else
  None.  (* out of range *)

Lemma classify_3_is_severe : classify_severity 3 = Some Severe.
Proof. reflexivity. Qed.

Lemma classify_8_is_severe : classify_severity 8 = Some Severe.
Proof. reflexivity. Qed.

Lemma classify_9_is_moderate : classify_severity 9 = Some Moderate.
Proof. reflexivity. Qed.

Lemma classify_12_is_moderate : classify_severity 12 = Some Moderate.
Proof. reflexivity. Qed.

Lemma classify_13_is_mild : classify_severity 13 = Some Mild.
Proof. reflexivity. Qed.

Lemma classify_15_is_mild : classify_severity 15 = Some Mild.
Proof. reflexivity. Qed.

(* Every valid GCS score yields Some severity *)
Theorem valid_score_classified : forall e v m,
  classify_severity (gcs_total e v m) <> None.
Proof.
  intros e v m.
  pose proof (gcs_bounds e v m) as [Hlo Hhi].
  unfold classify_severity.
  destruct (Nat.leb (gcs_total e v m) 8)  eqn:H8;  [discriminate |].
  destruct (Nat.leb (gcs_total e v m) 12) eqn:H12; [discriminate |].
  destruct (Nat.leb (gcs_total e v m) 15) eqn:H15; [discriminate |].
  apply Nat.leb_nle in H15. lia.
Qed.

(******************************************************************************)
(* SECTION 5: INTUBATION INDICATOR                                            *)
(******************************************************************************)

(* GCS <= 8 is the clinical threshold for considering intubation *)
Definition intubation_indicated (score : nat) : bool :=
  Nat.leb score 8.

Theorem severe_implies_intubation : forall score,
  classify_severity score = Some Severe ->
  intubation_indicated score = true.
Proof.
  intros score H.
  unfold classify_severity in H.
  unfold intubation_indicated.
  destruct (Nat.leb score 8) eqn:Hle.
  - reflexivity.
  - destruct (Nat.leb score 12) eqn:H12.
    + discriminate H.
    + destruct (Nat.leb score 15); discriminate H.
Qed.

Theorem mild_no_intubation : forall score,
  classify_severity score = Some Mild ->
  intubation_indicated score = false.
Proof.
  intros score H.
  unfold classify_severity in H.
  unfold intubation_indicated.
  destruct (Nat.leb score 8) eqn:H8.
  - discriminate H.
  - destruct (Nat.leb score 12) eqn:H12.
    + discriminate H.
    + destruct (Nat.leb score 15); [reflexivity | discriminate H].
Qed.

(******************************************************************************)
(* SECTION 6: SUBSCALE MONOTONICITY                                           *)
(******************************************************************************)

(* Higher subscale response -> higher or equal numeric score *)
Lemma eye_score_E1_min : forall e, eye_score E1_None <= eye_score e.
Proof. intros []; simpl; lia. Qed.

Lemma eye_score_E4_max : forall e, eye_score e <= eye_score E4_Spontaneous.
Proof. intros []; simpl; lia. Qed.

(* Total score is monotone in each subscale *)
Lemma gcs_monotone_eye : forall e1 e2 v m,
  eye_score e1 <= eye_score e2 ->
  gcs_total e1 v m <= gcs_total e2 v m.
Proof.
  intros e1 e2 v m H.
  unfold gcs_total. lia.
Qed.

Lemma gcs_monotone_verbal : forall e v1 v2 m,
  verbal_score v1 <= verbal_score v2 ->
  gcs_total e v1 m <= gcs_total e v2 m.
Proof.
  intros e v1 v2 m H.
  unfold gcs_total. lia.
Qed.

Lemma gcs_monotone_motor : forall e v m1 m2,
  motor_score m1 <= motor_score m2 ->
  gcs_total e v m1 <= gcs_total e v m2.
Proof.
  intros e v m1 m2 H.
  unfold gcs_total. lia.
Qed.

(******************************************************************************)
(* SECTION 7: FULL ASSESSMENT RECORD                                          *)
(******************************************************************************)

Record GCSAssessment : Type := mkGCS {
  gcs_eye    : EyeResponse;
  gcs_verbal : VerbalResponse;
  gcs_motor  : MotorResponse;
}.

Definition assess (g : GCSAssessment) : nat :=
  gcs_total (gcs_eye g) (gcs_verbal g) (gcs_motor g).

Definition assess_severity (g : GCSAssessment) : option Severity :=
  classify_severity (assess g).

Definition assess_intubation (g : GCSAssessment) : bool :=
  intubation_indicated (assess g).

(* Every GCS assessment has a defined severity *)
Theorem assessment_always_classified : forall g,
  assess_severity g <> None.
Proof.
  intros g.
  unfold assess_severity, assess.
  apply valid_score_classified.
Qed.

(* Example: deeply comatose patient *)
Definition deep_coma : GCSAssessment :=
  mkGCS E1_None V1_None M1_None.

Lemma deep_coma_score : assess deep_coma = 3.
Proof. reflexivity. Qed.

Lemma deep_coma_severe : assess_severity deep_coma = Some Severe.
Proof. reflexivity. Qed.

Lemma deep_coma_intubation : assess_intubation deep_coma = true.
Proof. reflexivity. Qed.

(* Example: fully conscious patient *)
Definition fully_conscious : GCSAssessment :=
  mkGCS E4_Spontaneous V5_Oriented M6_Obeys.

Lemma conscious_score : assess fully_conscious = 15.
Proof. reflexivity. Qed.

Lemma conscious_mild : assess_severity fully_conscious = Some Mild.
Proof. reflexivity. Qed.

Lemma conscious_no_intubation : assess_intubation fully_conscious = false.
Proof. reflexivity. Qed.

(* Example: moderate TBI *)
Definition moderate_tbi : GCSAssessment :=
  mkGCS E3_ToSound V3_Inappropriate M4_Withdrawal.

Lemma moderate_tbi_score : assess moderate_tbi = 10.
Proof. reflexivity. Qed.

Lemma moderate_tbi_severity : assess_severity moderate_tbi = Some Moderate.
Proof. reflexivity. Qed.

(******************************************************************************)
(* SECTION 8: SUBSCALE SCORE RANGES                                           *)
(******************************************************************************)

Lemma eye_score_range : forall e, 1 <= eye_score e <= 4.
Proof. intros []; simpl; lia. Qed.

Lemma verbal_score_range : forall v, 1 <= verbal_score v <= 5.
Proof. intros []; simpl; lia. Qed.

Lemma motor_score_range : forall m, 1 <= motor_score m <= 6.
Proof. intros []; simpl; lia. Qed.

(* The total is exactly the sum of the three subscale scores *)
Theorem gcs_total_decomposition : forall e v m,
  gcs_total e v m = eye_score e + verbal_score v + motor_score m.
Proof. reflexivity. Qed.

(******************************************************************************)
(* SECTION 9: SUMMARY                                                         *)
(******************************************************************************)

(*
  This file formalizes the Glasgow Coma Scale (GCS) in Coq.

  Structure:
    1. Subscales: EyeResponse (E1-E4), VerbalResponse (V1-V5),
       MotorResponse (M1-M6) as inductive types.
    2. Scoring functions: eye_score, verbal_score, motor_score, gcs_total.
    3. Bounds: GCS is always in [3, 15]; min and max are uniquely achieved.
    4. Severity classification: Severe (3-8), Moderate (9-12), Mild (13-15).
    5. Intubation indicator: GCS <= 8 triggers intubation consideration.
    6. Monotonicity: higher response -> higher total score.
    7. GCSAssessment record with computed severity and intubation fields.
    8. Three clinical examples: deep coma (3), moderate TBI (10), conscious (15).

  Key theorems:
    - gcs_bounds: 3 <= total <= 15 for all inputs
    - gcs_min_unique / gcs_max_unique: only one input achieves the extrema
    - valid_score_classified: every valid score maps to a severity class
    - severe_implies_intubation: GCS <= 8 always triggers intubation indicator
    - mild_no_intubation: GCS 13-15 never triggers intubation indicator
    - assessment_always_classified: all assessments have defined severity

  All proofs closed; no Admitted lemmas.
*)
