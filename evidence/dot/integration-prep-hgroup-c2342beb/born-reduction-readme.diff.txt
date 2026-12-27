diff --git a/knowledge/reports/PAPER_H/born_reduction/README.md b/knowledge/reports/PAPER_H/born_reduction/README.md
index 746e4cde..e3d3c275 100644
--- a/knowledge/reports/PAPER_H/born_reduction/README.md
+++ b/knowledge/reports/PAPER_H/born_reduction/README.md
@@ -115,6 +115,10 @@ Der erste Term sieht ein langes Fenster. Der zweite Term ist eine Teilfolge des
 
 [Kosten einer gemeinsamen Kurve](SameTime.lean) ergeben sich schon aus diesen Werten. Wenn für jedes genügend große $i$ und alle $n$ die Abweichung von einer einzigen Kurve $v(n)$ höchstens $\delta_i$ beträgt und $\delta_i\to d$, dann ist $2d\ge E/2$ für eine Achse beziehungsweise $2d\ge E$ für die Summe. Die Kurve darf beliebig sein. Der Satz verallgemeinert die Untergrenze für die [ruhige Einheitsbank](../single_omega/OneHistory.lean). Bei $E>0$ scheitert die gleichmäßig genaue Identifikation mit derselben Ausgabekurve auf derselben Pulsuhr. Das betrifft weder einen bloß punktweisen Vergleich bei festem $n$ noch ein Modell mit skalierten Uhren oder breitenabhängigen Beobachtungsgrößen einer gemeinsamen Bahn.
 
+### 3.3 Gegenprobe mit demselben Eingangspaar
+
+Die [ergänzende Prüfung](reference/README.md) hält auch die Stelle und die Pulszahl fest und wechselt nur die Drehung nach der Mischung. Bei Einheitsbank unterscheiden sich die beiden Grenzkontraste stets um $2/5$. Die kleinste gemeinsame Schranke für ihre Beträge ist $1/5$. Ein einziges festes Paar mit dieser Energie erreicht sie. In beiden Wörtern bleibt dann ab hinreichender Breite eine Mehrheit dauerhaft geschützt, die Richtungen sind entgegengesetzt.
+
 ## 4. Woher das Viertel kommt
 
 Die Energien der rückwärts transportierten Vektoren dürfen nicht mit erneut eingespeister Energie verwechselt werden. Bei $M_b=\min(b,N_b)$ ergibt [BornClock.finite_tail](BornClock.lean) für das Intervall $[M_b,N_b)$ einer Achse
