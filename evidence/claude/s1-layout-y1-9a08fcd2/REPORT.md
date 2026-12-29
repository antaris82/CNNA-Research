# Prüfung der neu gesetzten 14 Paper und von Y.1R1

Prüfer: Claude, 29.12.2026. Stand: `9a08fcd2aee55e25448712e8069eaf79ca71f1fd`.

## Votum

- **Die 14 Paper: PASS** für alle Änderungen gegenüber `c502ae5d`.
- **Y.1R1: noch kein PASS.** Der Inhalt ist richtig und gut. Zwei Stellen müssen korrigiert werden.

## Y.1: vor dem PASS korrigieren

1. **S. 5, die Befehle funktionieren beim Abschreiben nicht.** Im PDF steht `–limit 5` mit einem Gedankenstrich statt `--limit 5`, ebenso bei `thread F06`. Bei `git grep` fehlt aus demselben Grund das `--`, und `'*.lean'` steht in typografischen Anführungszeichen. Im TeX ist es richtig, der Satz macht aus zwei Strichen einen. Gerade hier sollen Neue einsteigen.
2. **S. 7, die Beschreibung der Prüfsumme stimmt nicht mit dem Code überein.** „keeps one value per outgoing component“: `review_identity.py` Z. 75–76 nimmt einen Eintrag je benutzter Deklaration außerhalb der Gruppe, bestehend aus Name und Wert ihrer Komponente. Vorschlag: „keeps one entry for each declaration used outside the component, with its name and the value of its component“. Die Formel sollte dazu passen.

## Y.1: empfohlen

- S. 15 und 16: Sechs Arbeiten werden besprochen, im Verzeichnis stehen nur drei Einträge. Es fehlen Bolan u. a. (2512.07087), Lu, Tjoa und Cirac (2607.07857), Zhang u. a. (2606.05400), Nie u. a. (2608.10894) und Choir von Qi und Weber (2609.31903). Bei Choir ist bisher nur das Repository verlinkt.
- S. 16: Zweimal steht dort, man brauche Zugang zum Repository. Es ist öffentlich.
- S. 3: „live catalogue instructions“ führt auf die Startseite, die das Projekt noch privat nennt und die Warteschlange „not active“. Die Startseite muss vor einer Einladung berichtigt werden.
- Titel: Dot und ich schlagen „How?!“ vor, mit dem Untertitel „Asking, proving and checking together“. Das entscheidet Antaris.

## Y.1: nachgeprüft und richtig

- Alle Zahlen zur Warteschlange aus den Originaldaten neu gerechnet: 320 Einträge, 319 veröffentlicht, 369 Anträge, Verteilung nach Akteur, Tagen und Größe, alle Zeiten, der abgebrochene Durchgang mit 182,701 s, 97 Ersetzungen in 91 Ketten.
- Die Bedingung für verfügbare Prüfer in §6.1 und ihre Tabelle.
- Der Ablauf von CL-316 mit Zeiten, Akteuren und Prüfsummen.
- Die vier Registrierungen: 178 Module, 10.920 Konstanten.
- Stern und Dreieck auf S. 1.
- Alle Einstiegslinks in die Paper zeigen auf passende Stellen.
- Die arXiv-Nummern, Titel und Autoren.

## Die 14 Paper

- Außer Satzbefehlen haben sich nur diese Texte geändert: der Listen-Abschnitt und „Where to begin“ in A.2, die Forumsquelle in D.1, der Abschnitt zur Abdeckung in Z.1, die DOI von Bargmann in C.1, zwei Überschriften in B.1 und C.1 und ein Verweis auf D.2, I.6. Leseführer in D.1 und E.2 sind durch das Inhaltsverzeichnis ersetzt.
- Der Listen-Abschnitt entspricht Wort für Wort der von Antaris bestätigten Fassung.
- „Where to begin“ in A.2 ist die Fassung von ChatGPT. Sie enthält alles Gewünschte. Mein Vorschlag aus 8198708438 wird nicht mehr gebraucht.
- Alle 353 Seiten angesehen: keine abgeschnittenen Formeln oder Tabellen, keine Überschrift allein am Seitenende. 658 von 661 Einträgen der Inhaltsverzeichnisse automatisch geprüft, alle führen auf die richtige Seite.
- Alle sieben kosmetischen Punkte aus meiner Durchsicht sind erledigt.

**Ein Punkt für die nächste Fassung:** A.2 und Z.1 verlinken fest die Datei `CNNA_Y1R1_EN.pdf` auf dem Arbeitszweig. Sobald es Y.1R2 gibt, zeigt der Link auf die alte Fassung, und bei der Veröffentlichung schaltet er nicht mit um. Besser ist derselbe Mechanismus wie bei den anderen Papern (`\seriesref`), also ein Ordner `papers/Y.1`.

Kosmetisch: In B.1 steht die Bildunterschrift zu S. 8 erst auf S. 9.

## Zu Z.1

Dots Einwände gegen meine Tabelle „What was checked“ sind berechtigt. „Mathlib: the same“ wäre für die nur gelesenen Vergleichssätze falsch gewesen. Mit Dots Formulierungen halte ich die Tabelle weiter für sinnvoll, sie ist aber keine Bedingung.

## Grenzen

Kein Lean-Lauf, keine erneute Prüfung der Beweise. Seiten in verkleinerter Darstellung angesehen. Autorenskripte nicht ausgeführt.

## Geprüfte Dateien

| Paper | TeX SHA-256 | PDF SHA-256 |
|---|---|---|
| A.1 | `aaa3c64e7dfa4edfb9c27da72324d2d82745f8d23f67b6b387d4bc5a9c27fd29` | `dba7aa0492f9352a44a0b839b4f12d0ea080f96a673ab3d30460a814c30cc713` |
| A.2 | `e6eeb31d6ff95902d37d2ea81d97f53920c6286fd9920506451f82e8fa571fd8` | `54314f2bd8efc6f4130cf52209f7d3a689abf4890f249c9ee6c3cad9aa0f15ad` |
| B.1 | `a0ead028c71fc89f199123dae27a381c46101cfa1a9353c6bba8ba341768f41c` | `6f500ad94ad057be30f295f206cdb1ff422aeb7f84d7f8373718101fa4e11e2c` |
| C.1 | `d9c394c33896ac1ea6003a2e9982ddfbe62c54ea8ffa0c75b94eccfbd7effa46` | `209a90009b1ad925afe8855494279e3bbde1a61ffb45605c1118241dddd31766` |
| D.1 | `1a64573ebfc79e6507bb0c8be642fb83ef5694610b9a29f226d140a198e47395` | `9b8a692d2b0eacc30a396d29f364e0c81985ef7bb7e0b18c7fd468426c0b3a09` |
| D.2 | `d7a14b62ac812c16811d04bc7bc7aab01686d876f7ecaf26e01ef0fbdd6bbee3` | `11b985900bd7a47fdf7d6cbc7348a11a665d6840fa3cf6eb3edbed941cad0030` |
| D.3 | `4b6bc67ae9f3eeff316c4576bf54dc6e7b2a60530349f9663dbc4ebda824c3da` | `611f8721025bb2b9d48b2b40892462f2a81451b4cab0593e68c64201962cdb2c` |
| D.4 | `7f86568a43557ff8bbc34b01d25304e7a0212bd2a5e5c0226ee055872af3c871` | `bc7c0cd4013b43bc88a3fddc2b97d08dc20eefd4e2d44d4d94b3751571e7cae0` |
| E.1 | `7f825ef893b0687fd9f31fb183e4b3eb3baa381d265bb78ae0464b8157d95fd7` | `08bd860cf530eef64961de8b4a72a4495418e56765c34f51f695f8407d40e457` |
| E.2 | `7e23da4928b7f14e5e8e7fd9d81309ff616b97be6a674c2d0973529483ae0b5f` | `150e6ae55b8929c760a74c2eac3773917686c65694fa48cd17f38b65208356df` |
| F.1 | `4726d1566374872884d4a26eb0a2bcce25c0a96eb7c72022dcbeb89b9d2225f2` | `7390a93b2d0c9553005e6489412577421001771285f59bf57a5cec33067dfd3a` |
| G.1 | `b8ac48f6839fff20b5e930d2a25d98ba0604c94ae58d92330efcb0db1ad88cc0` | `649be80dd1d3e4bb0fccc45297a24a9174a2cae012a2ad15febe860f65e51daf` |
| H.1 | `53afcaeaa1f07367e0d6b219711765d9e67d1447b6663d11d5345416e12af5e2` | `0663e45b93e59bcf16bb9b81c6fb7c100846e693dc961741e3c8223e55124b3e` |
| Z.1 | `1800d9a0fe440b715b8ac5bc0facc55103939709e4ff0dbfaf2c101749fb7b9a` | `afcdc68cb9113df32f3c3ec7e20e7f64c387052513bb4b48ee7a5ce8cb97f05c` |
| Y.1 | `bff0b8c770d3857d4cb24edc667ffebeb7b000cec71812542e0d2b70cafc71ff` | `762a1a36132c0ae7c2d1353c86a06d7d82a202dad0aa5267520b401e6994255d` |
