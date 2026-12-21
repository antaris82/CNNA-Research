# Eine gemeinsame Bahn auf Ω

Geprüfter CNNA-Stand `6e9267614d8673556c64823b155b793314ef9fb5`. Die Verweise auf `Phase3_…` beginnen in `PHASE_III/`. In `knowledge/RESEARCH.sqlite` führt `_review_changes` CL-104 und CL-109 als geschlossen, CL-160 als `candidate_accepted`. Die weitergehenden Prüffragen CL-271, CL-272, CL-273 und CL-276 sind offen. Die vier hier beschriebenen neuen Lean-Dateien gehören zu diesem Arbeitsstand.

## Was bereits auf dem Träger geschieht

Setze $a=\mathrm{cl104A}(b)$ und $q=\mathrm{cl104Beta}(b)$. Das Vorzeichen von $q$ geht in die Phase ein. Es gilt $a^2+q^2=1$. Beide Zahlen sind die Koordinaten des tatsächlichen Doppeltakts in `Phase3_0212/CL104TwoTick.lean`, Zeilen 43–79. Derselbe Code liefert mit `cl104_final_read_contrast` den Unterschied $-q^2x$ zwischen einer abschließenden und einer wiederholten Projektion.

- In `Phase3_0250/CL160NativeO6Concurrent.lean` zeigen `step`, `fresh` und `retained` einen reversibel realisierbaren Ablauf mit zwei Ausgängen. Nach leerem Zulauf teilen sie dieselbe skalare Quelle. Die frischen Amplituden $qe$ und $qae$ haben dann ein festes Verhältnis.
- `CL160NativeClosedReturn.lean`, `round_reads` und `orbit_ledger`, liefert echte Rückkopplung. Bei freiem rechten Eingang wird $(u,v)$ zunächst in $(d,w)=(au-qv,qu+av)$ gedreht. Aktiv bleiben $(ad,w)$, abgegeben wird $qd$. Für $d=0$ bleibt die volle aktive Energie. Eine isotrope Dämpfung $a$ beider Komponenten wäre hier falsch. Allgemein muss für einen isometrischen Schritt mit Überlebensblock $aU$ und orthogonaler Abgabe $D$ gelten $D^*D=q^2I_2$. Für $q\ne0$ reicht dafür ein einziger reeller Abgabekanal nicht aus. Das Rangargument ist eine mathematische Folgerung.
- Die stärkere Fünfarmkonstruktion in `Phase3_0253/CR5901637bMemoryGeometry.lean` und `CR5901637bMemoryLaw.lean` nutzt schon zwei orthogonale Quellmoden $U,W$. Aus `leak_bank`, `leak_spare`, `bank_split` und `fly` folgt für `drive false` die Restamplitude $a^2x$ und die frische Abgabe $q(1+ia)x$. Das Überlebensgewicht ist $a^4$. Bei `drive true` tritt eine Spiegelung hinzu. `CR5901637bBankPath.lean` zeigt in `no_oriented_output_swap` die Grenze einer gemeinsamen orientierten Drehung für den Wechsel der beiden bevorzugten Eingänge.
- `CL160NativeSamplingMoment.lean`, Zeilen 193–249 und 330–346, verknüpft die geometrischen Gewichte mit dem einzelnen Auslass und führt eine Phase als getrennte Folge. `Phase3_0212/C109Feeder.lean`, Zeilen 135–218, gewinnt dieselben quadratischen Gewichte für eine vorgegebene binäre Einspeisung. Die Verbindung zu einer durchgehend laufenden, rotierenden und emittierenden Quelle erfordert einen zusätzlichen Beweis.

## Neuer Anschluss in Lean

`src/SixArm.lean` beschreibt mit `six` eine konkrete Geometrie, auf der zwei getrennte Kopien von `ewBridgeOutletStep` laufen. Die Kinder 0 und 2 sind Ausgänge, 1 und 3 Eingänge, 4 und 5 die beiden Quellmoden. Anschließend wirkt `r174AmbientRotation` nur auf der Quelle. Verwendet werden die globalen Inversen und Transportgesetze in `Phase3_0212/CL104Outlet.lean`, Zeilen 204–280, und `Interfaces/LocalGlobalBridge/Rootless_Global/G639HaarAmbientRotation.lean`, Zeilen 47–164. `pair` und `reversible` gelten für die gesamte benannte Ω-Energievervollständigung bei jeder festen Einheitsdrehung $z$.

`src/SixArmBridge.lean` beweist mit `read_step` und `read_path` für **jeden** Gesamtzustand und jeden endlichen Takt die exakte Übereinstimmung der ausgelesenen Bahn mit `JointStep.run`. Dabei steht $x$ für die beiden Quellkoordinaten, $w$ für den nächsten Zulauf und $y$ für das neue Ausgangspaar. Es gilt

$$
x'=z(ax-qw),\qquad y=qx+aw.
$$

Der Rest des Zulaufs rückt vor, frühere Ausgänge bleiben nach Alter verschoben erhalten. Für die Präparation `prepare` ist der Zulauf leer und bleibt es. Erst daraus folgt die Faktorisierung $y_k=q a^k z^k x_0$. Allgemeiner Zulauf darf nicht weggelassen werden. Die Auslesung ist eine Abbildung vom Ω-Träger auf Koordinaten. Es ist keine Surjektivität auf beliebige, insbesondere nicht quadratsummierbare, Folgen bewiesen.

`src/SixArmInput.lean` schließt die umgekehrte Existenzfrage für endlich belegten Zulauf und leeres Ausgabeband. `read_assign` realisiert jede vorgegebene Quellkoordinate und eine beliebige endliche Liste von Eingangswerten auf Ω. Bei Mehrfachangaben zum selben Alter hat der erste Eintrag Vorrang. `read_three` liefert drei direkt aufeinanderfolgende Werte. Die Präparation erfolgt einmalig, danach wird nur der feste Schritt iteriert.

`src/SixArmReadout.lean` konstruiert am selben Alter die Summen- und Differenzpakete der beiden Ausgänge. Ihre Normquadrate sind 2. `packet_opposite`, `packet_disjoint`, `orthogonal_residual` und `idempotent` belegen Orthogonalität und Projektionswirkung. `scores` und `c109_comparison` beweisen die Energien $(y_1\pm y_2)^2/2$ sowie deren Gleichheit mit den C109-Registerenergien für diese Eingabewerte. Die eigentlichen C109-Speicherzustände und ihr binärer Standort werden hier nicht mit den sechs Armen identifiziert.

Der Bau wählt Verschaltung, Rotor, Analysator und Präparation. Im Spezialfall $z=a+iq$ verwenden Drehung und Auslass dieselben Koeffizienten. Eine eindeutige Auswahl durch Ω, ein einzelnes Ereignis, eine Wahrscheinlichkeit oder eine physische Zeiteinheit folgen daraus nicht. Die Unterscheidung zwischen Abgabe, Kontrast und Einzelergebnis entspricht `knowledge/reports/PAPER_E/pre_detection/CNNA_Vor_dem_Detektor.md`, Abschnitt 3. Der Anschluss an Paper H betrifft die gemeinsame Bahn aus `knowledge/reports/PAPER_H/omega_regime/CNNA_Omega_Regime.md`, Abschnitt 2.

Der gemeinsame Prüflauf in log/replay.txt enthält die vier Module und die Axiomabfragen für ihre öffentlichen Sätze.
